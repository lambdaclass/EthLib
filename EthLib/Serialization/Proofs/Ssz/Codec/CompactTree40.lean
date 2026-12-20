module

public import EthLib.Serialization.Ssz.Codec.Scheme40
public import EthLib.Serialization.Proofs.Ssz.Codec.BindingPacking
public import EthLib.Serialization.Proofs.Ssz.Codec.LengthBinding
public import EthLib.Serialization.Proofs.Ssz.Merkle.Merkleize

/-!
# SSZ-40 Packing Injectivity & Compact-Tree Constructive Collision Extraction

1. Width and injectivity laws for both SSZ-40 packing modes (`padded32` and `packed40`).
2. `CompactTree40`: a symbolic Merkle tree with O(1) `zeroSubtree depth` nodes so
   collision extraction never expands $2^{\text{depth}}$ zero leaves.
3. `findTreeCollision40`: constructive 80-byte collision extractor proved both sound
   (every `some (a, b)` satisfies `a.size = 80 ∧ b.size = 80 ∧ a ≠ b ∧ hash a = hash b`)
   and complete for bounded and progressive 40-byte trees.
-/

@[expose] public section

namespace EthLib.Serialization.Ssz

/-! ## Width and injectivity of 40-byte nodes, packing, and mixing words -/

theorem zeroNode40_size : zeroNode40.size = 40 := by
  simp [zeroNode40, nodeWidth40]

theorem lift40_size {c : Bytes} (hc : c.size = 32) : (lift40 c).size = 40 := by
  simp [lift40, hc]

theorem lift40_injective {a b : Bytes} (h : lift40 a = lift40 b) : a = b := by
  unfold lift40 at h
  have hd : a.data ++ Array.replicate 8 (0 : UInt8) = b.data ++ Array.replicate 8 (0 : UInt8) := by
    have := congrArg ByteArray.data h
    simpa [ByteArray.data_append] using this
  have hsz : a.data.size = b.data.size := by
    have := congrArg Array.size hd
    simp only [Array.size_append, Array.size_replicate] at this
    omega
  apply ByteArray.ext
  apply Array.ext hsz
  intro i hi hj
  have hi' : i < (a.data ++ Array.replicate 8 (0 : UInt8)).size := by
    rw [Array.size_append]; omega
  have hj' : i < (b.data ++ Array.replicate 8 (0 : UInt8)).size := by
    rw [Array.size_append]; omega
  have hget : (a.data ++ Array.replicate 8 (0 : UInt8))[i]'hi' =
      (b.data ++ Array.replicate 8 (0 : UInt8))[i]'hj' := by
    have hbang := congrArg (fun arr : Array UInt8 => arr[i]!) hd
    rwa [getElem!_pos _ i hi', getElem!_pos _ i hj'] at hbang
  rwa [Array.getElem_append_left hi, Array.getElem_append_left hj] at hget

theorem packBytesWidth_size {w : Nat} (hw : 0 < w) (data : Bytes) :
    (packBytesWidth w data).size = (data.size + w - 1) / w := by
  unfold packBytesWidth
  have hne : w ≠ 0 := by omega
  simp [hne]

theorem packBytesWidth_chunk_size {w : Nat} (hw : 0 < w) (data : Bytes)
    {c : Bytes} (hc : c ∈ packBytesWidth w data) : c.size = w := by
  unfold packBytesWidth at hc
  have hne : w ≠ 0 := by omega
  simp only [hne, ↓reduceIte] at hc
  rw [Array.mem_def] at hc
  simp only [Array.toList_ofFn, List.mem_ofFn] at hc
  obtain ⟨idx, rfl⟩ := hc
  simp

theorem packBytesWidth_get {w : Nat} (hw : 0 < w) (data : Bytes) (chunk off : Nat)
    (hchunk : chunk < (packBytesWidth w data).size) (hoff : off < w)
    (hpos : chunk * w + off < data.size) :
    ((packBytesWidth w data)[chunk]'hchunk)[off]'(by
      rw [packBytesWidth_chunk_size hw data (Array.getElem_mem hchunk)]; exact hoff) =
      data[chunk * w + off]'hpos := by
  have hne : w ≠ 0 := by omega
  have hchunk' : chunk < (data.size + w - 1) / w := by
    simpa [packBytesWidth_size hw] using hchunk
  simp only [packBytesWidth, hne, ↓reduceIte, Array.getElem_ofFn]
  change (Array.ofFn fun off : Fin w => EthLib.Base.byteAtOrZero data (chunk * w + off.val))[off]'(by simp [hoff]) =
    data[chunk * w + off]'hpos
  simp [EthLib.Base.byteAtOrZero, hpos]

theorem packBytesWidth_injective {w : Nat} (hw : 0 < w) {left right : Bytes}
    (lengths : left.size = right.size)
    (packed : packBytesWidth w left = packBytesWidth w right) : left = right := by
  apply ByteArray.ext
  apply Array.ext lengths
  intro i hi hj
  have hil : i < left.size := hi
  have hir : i < right.size := hj
  have position : i % w < w := Nat.mod_lt _ hw
  have indexEq : i / w * w + i % w = i := by
    simpa [Nat.mul_comm] using Nat.div_add_mod i w
  have inLeft : i / w < (packBytesWidth w left).size := by
    rw [packBytesWidth_size hw]
    have hmul : i / w * w ≤ i := by
      have := Nat.div_add_mod i w
      omega
    have hle : (i / w + 1) * w ≤ left.size + w - 1 := by
      rw [Nat.add_mul, Nat.one_mul]
      omega
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
      ((Nat.le_div_iff_mul_le hw).mpr hle)
  have inRight : i / w < (packBytesWidth w right).size := packed ▸ inLeft
  have a := packBytesWidth_get hw left (i / w) (i % w) inLeft position (by omega)
  have b := packBytesWidth_get hw right (i / w) (i % w) inRight position (by omega)
  simp only [indexEq] at a b
  change left[i]'hil = right[i]'hir
  rw [← a, ← b]
  congr 1
  have hbang := congrArg (fun chunks : Array Bytes => chunks[i / w]!) packed
  rwa [getElem!_pos _ (i / w) inLeft, getElem!_pos _ (i / w) inRight] at hbang

theorem packBytes40_size (mode : PackingMode) (data : Bytes) :
    (packBytes40 mode data).size = chunksForBytes40 mode data.size := by
  cases mode with
  | padded32 =>
    simp [packBytes40, packBytes_size, chunksForBytes40, chunkWidth, bytesPerChunk]
  | packed40 =>
    simp [packBytes40, packBytesWidth_size (by decide : 0 < 40), chunksForBytes40, chunkWidth]

theorem packBytes40_chunk_size (mode : PackingMode) (data : Bytes)
    {c : Bytes} (hc : c ∈ packBytes40 mode data) : c.size = 40 := by
  cases mode with
  | padded32 =>
    simp only [packBytes40, Array.mem_map] at hc
    obtain ⟨c32, hc32, rfl⟩ := hc
    obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hc32
    have h32 : (packBytes data)[i].size = 32 := by
      simpa [bytesPerChunk] using packBytes_chunk_size data i hi
    exact lift40_size h32
  | packed40 =>
    exact packBytesWidth_chunk_size (by decide : 0 < 40) data hc

theorem packBytes40_injective (mode : PackingMode) {left right : Bytes}
    (lengths : left.size = right.size)
    (packed : packBytes40 mode left = packBytes40 mode right) : left = right := by
  cases mode with
  | padded32 =>
    simp only [packBytes40] at packed
    apply packBytes_injective lengths
    have hsz : (packBytes left).size = (packBytes right).size := by
      have := congrArg Array.size packed
      simpa using this
    apply Array.ext hsz
    intro i hi hj
    apply lift40_injective
    have hi' : i < ((packBytes left).map lift40).size := by simpa using hi
    have hj' : i < ((packBytes right).map lift40).size := by simpa using hj
    have hbang := congrArg (fun arr : Array Bytes => arr[i]!) packed
    rw [getElem!_pos _ i hi', getElem!_pos _ i hj', Array.getElem_map, Array.getElem_map] at hbang
    exact hbang
  | packed40 =>
    exact packBytesWidth_injective (by decide : 0 < 40) lengths packed

theorem packedBits40_size (mode : PackingMode) (data : Array Bool) :
    (packedBits40 mode data).size = chunksForBits40 mode data.size := by
  unfold packedBits40
  rw [packBytes40_size]
  have hbsz : (packBits data ((data.size + 7) / 8)).size = (data.size + 7) / 8 := by
    simp [packBits]
  rw [hbsz]
  unfold chunksForBytes40 chunksForBits40
  cases mode <;> simp [chunkWidth] <;> omega

theorem packedBits40_chunk_size (mode : PackingMode) (data : Array Bool)
    {c : Bytes} (hc : c ∈ packedBits40 mode data) : c.size = 40 :=
  packBytes40_chunk_size mode _ hc

theorem packedBits40_injective (mode : PackingMode) {left right : Array Bool}
    (lengths : left.size = right.size)
    (packed : packedBits40 mode left = packedBits40 mode right) : left = right := by
  apply packBits_injective lengths (byteCount := (left.size + 7) / 8) (by omega)
  apply packBytes40_injective mode (by simp [packBits, lengths])
  simpa [packedBits40, lengths] using packed

theorem packElements40_chunk_size (mode : PackingMode) (parts : List Bytes)
    {c : Bytes} (hc : c ∈ packElements40 mode parts) : c.size = 40 :=
  packBytes40_chunk_size mode _ hc

theorem packElements40_injective (mode : PackingMode) {shape : Desc} {width : Nat}
    {left right : List Value} {leftParts rightParts : List Bytes}
    (sound : shape.wellFormed = .ok ()) (fixed : shape.fixedSize = some width)
    (counts : left.length = right.length)
    (leftFits : ∀ value ∈ left, Fits shape value)
    (rightFits : ∀ value ∈ right, Fits shape value)
    (leftWrote : serializeEach shape left = .ok leftParts)
    (rightWrote : serializeEach shape right = .ok rightParts)
    (packed : packElements40 mode leftParts = packElements40 mode rightParts) : left = right := by
  have leftWidths := serializeEach_widths shape left leftParts width fixed leftWrote
    (fun value member _ wrote => serialize_size_of_wellFormed sound (leftFits value member)
      fixed wrote)
  have rightWidths := serializeEach_widths shape right rightParts width fixed rightWrote
    (fun value member _ wrote => serialize_size_of_wellFormed sound (rightFits value member)
      fixed wrote)
  apply serializeEach_concat_injective sound fixed counts leftFits rightFits leftWrote rightWrote
  apply packBytes40_injective mode
  · rw [concatParts_size width leftParts leftWidths, concatParts_size width rightParts rightWidths,
      serializeEach_length shape left leftParts leftWrote,
      serializeEach_length shape right rightParts rightWrote, counts]
  · simpa [packElements40, fold_parts_eq_concat] using packed

theorem lengthWord40_size (n : Nat) : (lengthWord40 n).size = 40 := by
  apply lift40_size
  simp [uintBytes, bytesPerChunk]

theorem lengthWord40_injective {a b : Nat} (ha : a < 2 ^ 256) (hb : b < 2 ^ 256)
    (heq : lengthWord40 a = lengthWord40 b) : a = b := by
  have hlw : uintBytes bytesPerChunk a = uintBytes bytesPerChunk b := lift40_injective heq
  have h1 : lengthWord a = .ok (uintBytes bytesPerChunk a) := by
    unfold lengthWord bitsPerChunk bytesPerChunk
    have : ¬ (2 ^ (8 * 32) ≤ a) := by omega
    simp [this, Pure.pure, Except.pure]
  have h2 : lengthWord b = .ok (uintBytes bytesPerChunk b) := by
    unfold lengthWord bitsPerChunk bytesPerChunk
    have : ¬ (2 ^ (8 * 32) ≤ b) := by omega
    simp [this, Pure.pure, Except.pure]
  exact lengthWord_injective h1 (by rw [h2, hlw])

theorem activeFieldsWord40_size (active : List Bool) : (activeFieldsWord40 active).size = 40 := by
  apply lift40_size
  simp [packBits, bytesPerChunk]

theorem selectorWord40_size {s : Nat} {w : Bytes} (hw : selectorWord40 s = .ok w) :
    w.size = 40 := by
  unfold selectorWord40 at hw
  cases h : checkSelector s with
  | error e => simp [h] at hw
  | ok _ =>
    simp [h] at hw
    rw [← hw]
    exact lengthWord40_size s

/-! ## Compact symbolic 40-byte Merkle tree and constructive collision extractor -/

/-- A 40-byte hash function produces 40-byte digests on all inputs. -/
def Width40 (hash : ByteArray → ByteArray) : Prop :=
  ∀ m : ByteArray, (hash m).size = 40

/-- An explicit 80-byte collision witness for `hash`. -/
def Collision80 (hash : ByteArray → ByteArray) (a b : ByteArray) : Prop :=
  a.size = 80 ∧ b.size = 80 ∧ a ≠ b ∧ hash a = hash b

theorem combine40_size {hash : ByteArray → ByteArray} (hw : Width40 hash) (l r : Bytes) :
    (combine40 hash l r).size = 40 := by
  unfold combine40
  exact hw (l ++ r)

theorem zeroRoot40_size {hash : ByteArray → ByteArray} (hw : Width40 hash) (d : Nat) :
    (zeroRoot40 hash d).size = 40 := by
  induction d with
  | zero => exact zeroNode40_size
  | succ d _ => exact combine40_size hw _ _

/-- Compact Merkle tree with O(1) symbolic `zeroSubtree depth` nodes. -/
inductive CompactTree40 where
  | leaf (val : Bytes)
  | zeroSubtree (depth : Nat)
  | branch (left right : CompactTree40)
  deriving Repr

/-- Every explicit leaf in `t` has width 40 bytes. -/
def CompactTree40.wellSized : CompactTree40 → Prop
  | .leaf v => v.size = 40
  | .zeroSubtree _ => True
  | .branch l r => l.wellSized ∧ r.wellSized

/-- Evaluate a `CompactTree40` to its 40-byte root under `hash`. -/
def CompactTree40.eval (hash : ByteArray → ByteArray) : CompactTree40 → Bytes
  | .leaf v => v
  | .zeroSubtree d => zeroRoot40 hash d
  | .branch l r => combine40 hash (l.eval hash) (r.eval hash)

theorem CompactTree40.eval_size {hash : ByteArray → ByteArray} (hw : Width40 hash)
    {t : CompactTree40} (hs : t.wellSized) : (t.eval hash).size = 40 := by
  induction t with
  | leaf v => exact hs
  | zeroSubtree d => exact zeroRoot40_size hw d
  | branch l r _ _ => exact combine40_size hw _ _

/-- Size measure on `CompactTree40` ensuring termination when unfolding `zeroSubtree`. -/
def CompactTree40.measure : CompactTree40 → Nat
  | .leaf _ => 1
  | .zeroSubtree d => d + 1
  | .branch l r => l.measure + r.measure + 1

/-- Constructive 80-byte collision extractor on two `CompactTree40`s.
Never expands matching `zeroSubtree d` nodes, and unfolds `zeroSubtree (d + 1)` only
along branches that actually contain non-zero data on the opposite side. -/
def findTreeCollision40 (hash : ByteArray → ByteArray) :
    CompactTree40 → CompactTree40 → Option (ByteArray × ByteArray)
  | .branch l1 r1, .branch l2 r2 =>
    let lv1 := l1.eval hash
    let rv1 := r1.eval hash
    let lv2 := l2.eval hash
    let rv2 := r2.eval hash
    if combine40 hash lv1 rv1 != combine40 hash lv2 rv2 then none
    else if lv1 != lv2 || rv1 != rv2 then
      some (lv1 ++ rv1, lv2 ++ rv2)
    else
      match findTreeCollision40 hash l1 l2 with
      | some col => some col
      | none => findTreeCollision40 hash r1 r2
  | .branch l1 r1, .zeroSubtree (d + 1) =>
    let lv1 := l1.eval hash
    let rv1 := r1.eval hash
    let z := zeroRoot40 hash d
    if combine40 hash lv1 rv1 != combine40 hash z z then none
    else if lv1 != z || rv1 != z then
      some (lv1 ++ rv1, z ++ z)
    else
      match findTreeCollision40 hash l1 (.zeroSubtree d) with
      | some col => some col
      | none => findTreeCollision40 hash r1 (.zeroSubtree d)
  | .zeroSubtree (d + 1), .branch l2 r2 =>
    let z := zeroRoot40 hash d
    let lv2 := l2.eval hash
    let rv2 := r2.eval hash
    if combine40 hash z z != combine40 hash lv2 rv2 then none
    else if z != lv2 || z != rv2 then
      some (z ++ z, lv2 ++ rv2)
    else
      match findTreeCollision40 hash (.zeroSubtree d) l2 with
      | some col => some col
      | none => findTreeCollision40 hash (.zeroSubtree d) r2
  | _, _ => none
termination_by t1 t2 => t1.measure + t2.measure
decreasing_by
  all_goals simp [CompactTree40.measure] <;> omega

theorem pair_collision40 {hash : ByteArray → ByteArray} {l1 r1 l2 r2 : Bytes}
    (hl1 : l1.size = 40) (hr1 : r1.size = 40) (hl2 : l2.size = 40) (hr2 : r2.size = 40)
    (heq : combine40 hash l1 r1 = combine40 hash l2 r2)
    (hne : l1 ≠ l2 ∨ r1 ≠ r2) :
    Collision80 hash (l1 ++ r1) (l2 ++ r2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [ByteArray.size_append, hl1, hr1]
  · simp [ByteArray.size_append, hl2, hr2]
  · intro hsame
    have happ : l1.data ++ r1.data = l2.data ++ r2.data := by
      have := congrArg ByteArray.data hsame
      simpa [ByteArray.data_append] using this
    have hl1d : l1.data.size = 40 := hl1
    have hr1d : r1.data.size = 40 := hr1
    have hl2d : l2.data.size = 40 := hl2
    have hr2d : r2.data.size = 40 := hr2
    have hls : l1 = l2 := by
      apply ByteArray.ext
      apply Array.ext (by omega)
      intro i hi hj
      have hi' : i < (l1.data ++ r1.data).size := by simp; omega
      have hj' : i < (l2.data ++ r2.data).size := by simp; omega
      have hbang := congrArg (fun arr : Array UInt8 => arr[i]!) happ
      rw [getElem!_pos _ i hi', getElem!_pos _ i hj',
          Array.getElem_append_left hi, Array.getElem_append_left hj] at hbang
      exact hbang
    have hrs : r1 = r2 := by
      apply ByteArray.ext
      apply Array.ext (by omega)
      intro i hi hj
      have hi' : 40 + i < (l1.data ++ r1.data).size := by simp [hl1d, hr1d]; omega
      have hj' : 40 + i < (l2.data ++ r2.data).size := by simp [hl2d, hr2d]; omega
      have hbang := congrArg (fun arr : Array UInt8 => arr[40 + i]!) happ
      rw [getElem!_pos _ (40 + i) hi', getElem!_pos _ (40 + i) hj'] at hbang
      have a : (l1.data ++ r1.data)[40 + i]'hi' = r1.data[i]'hi := by
        rw [Array.getElem_append_right (by omega : l1.data.size ≤ 40 + i)]
        simp [hl1d]
      have b : (l2.data ++ r2.data)[40 + i]'hj' = r2.data[i]'hj := by
        rw [Array.getElem_append_right (by omega : l2.data.size ≤ 40 + i)]
        simp [hl2d]
      rwa [a, b] at hbang
    rcases hne with h | h
    · exact h hls
    · exact h hrs
  · exact heq

/-- **Soundness of `findTreeCollision40`**: every pair it returns is an explicit 80-byte
collision in `hash`. -/
theorem findTreeCollision40_sound {hash : ByteArray → ByteArray} (hw : Width40 hash)
    (t1 t2 : CompactTree40) (hs1 : t1.wellSized) (hs2 : t2.wellSized)
    {a b : ByteArray} (hfound : findTreeCollision40 hash t1 t2 = some (a, b)) :
    Collision80 hash a b := by
  match t1, t2 with
  | .branch l1 r1, .branch l2 r2 =>
    simp only [CompactTree40.wellSized] at hs1 hs2
    unfold findTreeCollision40 at hfound
    dsimp only at hfound
    split at hfound
    · cases hfound
    · rename_i hne_root
      have heq : combine40 hash (l1.eval hash) (r1.eval hash) =
          combine40 hash (l2.eval hash) (r2.eval hash) := by simpa using hne_root
      split at hfound
      · rename_i hdiff
        cases hfound
        have hne : l1.eval hash ≠ l2.eval hash ∨ r1.eval hash ≠ r2.eval hash := by
          simpa using hdiff
        exact pair_collision40 (CompactTree40.eval_size hw hs1.1) (CompactTree40.eval_size hw hs1.2)
          (CompactTree40.eval_size hw hs2.1) (CompactTree40.eval_size hw hs2.2) heq hne
      · cases hL : findTreeCollision40 hash l1 l2 with
        | some col =>
          simp only [hL] at hfound
          cases hfound
          exact findTreeCollision40_sound hw l1 l2 hs1.1 hs2.1 hL
        | none =>
          simp only [hL] at hfound
          exact findTreeCollision40_sound hw r1 r2 hs1.2 hs2.2 hfound
  | .branch l1 r1, .zeroSubtree (d + 1) =>
    simp only [CompactTree40.wellSized] at hs1
    unfold findTreeCollision40 at hfound
    dsimp only at hfound
    split at hfound
    · cases hfound
    · rename_i hne_root
      have heq : combine40 hash (l1.eval hash) (r1.eval hash) =
          combine40 hash (zeroRoot40 hash d) (zeroRoot40 hash d) := by simpa using hne_root
      split at hfound
      · rename_i hdiff
        cases hfound
        have hne : l1.eval hash ≠ zeroRoot40 hash d ∨ r1.eval hash ≠ zeroRoot40 hash d := by
          simpa using hdiff
        exact pair_collision40 (CompactTree40.eval_size hw hs1.1) (CompactTree40.eval_size hw hs1.2)
          (zeroRoot40_size hw d) (zeroRoot40_size hw d) heq hne
      · cases hL : findTreeCollision40 hash l1 (.zeroSubtree d) with
        | some col =>
          simp only [hL] at hfound
          cases hfound
          exact findTreeCollision40_sound hw l1 (.zeroSubtree d) hs1.1 trivial hL
        | none =>
          simp only [hL] at hfound
          exact findTreeCollision40_sound hw r1 (.zeroSubtree d) hs1.2 trivial hfound
  | .zeroSubtree (d + 1), .branch l2 r2 =>
    simp only [CompactTree40.wellSized] at hs2
    unfold findTreeCollision40 at hfound
    dsimp only at hfound
    split at hfound
    · cases hfound
    · rename_i hne_root
      have heq : combine40 hash (zeroRoot40 hash d) (zeroRoot40 hash d) =
          combine40 hash (l2.eval hash) (r2.eval hash) := by simpa using hne_root
      split at hfound
      · rename_i hdiff
        cases hfound
        have hne : zeroRoot40 hash d ≠ l2.eval hash ∨ zeroRoot40 hash d ≠ r2.eval hash := by
          simpa using hdiff
        exact pair_collision40 (zeroRoot40_size hw d) (zeroRoot40_size hw d)
          (CompactTree40.eval_size hw hs2.1) (CompactTree40.eval_size hw hs2.2) heq hne
      · cases hL : findTreeCollision40 hash (.zeroSubtree d) l2 with
        | some col =>
          simp only [hL] at hfound
          cases hfound
          exact findTreeCollision40_sound hw (.zeroSubtree d) l2 trivial hs2.1 hL
        | none =>
          simp only [hL] at hfound
          exact findTreeCollision40_sound hw (.zeroSubtree d) r2 trivial hs2.2 hfound
  | .leaf _, _ => simp [findTreeCollision40] at hfound
  | .zeroSubtree 0, _ => simp [findTreeCollision40] at hfound
  | .zeroSubtree (_ + 1), .leaf _ => simp [findTreeCollision40] at hfound
  | .zeroSubtree (_ + 1), .zeroSubtree _ => simp [findTreeCollision40] at hfound
  | .branch _ _, .leaf _ => simp [findTreeCollision40] at hfound
  | .branch _ _, .zeroSubtree 0 => simp [findTreeCollision40] at hfound
termination_by t1.measure + t2.measure
decreasing_by
  all_goals simp [CompactTree40.measure] <;> omega

/-! ## Bounded and progressive compact tree builders -/

/-- Build a compact bounded tree of `depth` for `chunks` starting at leaf `offset`. -/
def buildBoundedTree40 (chunks : Array Bytes) : Nat → Nat → CompactTree40
  | d, offset =>
    if chunks.size ≤ offset then .zeroSubtree d
    else match d with
      | 0 => .leaf (chunks[offset]?.getD zeroNode40)
      | d' + 1 =>
        .branch (buildBoundedTree40 chunks d' offset)
                (buildBoundedTree40 chunks d' (offset + 2 ^ d'))

theorem buildBoundedTree40_wellSized (chunks : Array Bytes)
    (hchunks : ∀ c ∈ chunks, c.size = 40) (d offset : Nat) :
    (buildBoundedTree40 chunks d offset).wellSized := by
  induction d generalizing offset with
  | zero =>
    unfold buildBoundedTree40
    split
    · trivial
    · rename_i hlt
      have hlt' : offset < chunks.size := by omega
      simp only [CompactTree40.wellSized, getElem?_pos, hlt', Option.getD_some]
      exact hchunks _ (Array.getElem_mem hlt')
  | succ d ih =>
    unfold buildBoundedTree40
    split
    · trivial
    · exact ⟨ih offset, ih (offset + 2 ^ d)⟩

theorem buildBoundedTree40_eval (hash : ByteArray → ByteArray) (chunks : Array Bytes)
    (d offset : Nat) :
    (buildBoundedTree40 chunks d offset).eval hash =
      subtreeRoot (combine40 hash) d (fun i => padded zeroNode40 chunks (offset + i)) := by
  induction d generalizing offset with
  | zero =>
    unfold buildBoundedTree40
    split
    · rename_i hge
      rw [subtreeRoot_zero]
      simp only [CompactTree40.eval, zeroRoot40, zeroRoot, padded, Nat.add_zero]
      have hnone : chunks[offset]? = none := Array.getElem?_eq_none hge
      rw [hnone]
      rfl
    · rw [subtreeRoot_zero]
      simp [CompactTree40.eval, padded]
  | succ d ih =>
    unfold buildBoundedTree40
    split
    · rename_i hge
      simp only [CompactTree40.eval, zeroRoot40]
      symm
      calc subtreeRoot (combine40 hash) (d + 1) (fun i => padded zeroNode40 chunks (offset + i))
          = subtreeRoot (combine40 hash) (d + 1) (fun _ => zeroNode40) := by
              apply subtreeRoot_congr
              intro i _
              simp only [padded, Array.getElem?_eq_none (by omega : chunks.size ≤ offset + i),
                Option.getD_none]
        _ = zeroRoot (combine40 hash) zeroNode40 (d + 1) :=
              subtreeRoot_const_zero (combine40 hash) zeroNode40 (d + 1)
    · simp only [CompactTree40.eval, subtreeRoot_halves]
      rw [ih offset, ih (offset + 2 ^ d)]
      congr 1
      apply subtreeRoot_congr
      intro i _
      have hidx : offset + 2 ^ d + i = offset + (i + 2 ^ d) := by omega
      rw [hidx]

private theorem eval_branch_none {hash : ByteArray → ByteArray} {l1 r1 l2 r2 : CompactTree40}
    (heval : combine40 hash (l1.eval hash) (r1.eval hash) =
      combine40 hash (l2.eval hash) (r2.eval hash))
    (hnone : findTreeCollision40 hash (.branch l1 r1) (.branch l2 r2) = none) :
    l1.eval hash = l2.eval hash ∧ r1.eval hash = r2.eval hash ∧
    findTreeCollision40 hash l1 l2 = none ∧ findTreeCollision40 hash r1 r2 = none := by
  unfold findTreeCollision40 at hnone
  dsimp only at hnone
  have h1 : (combine40 hash (l1.eval hash) (r1.eval hash) !=
      combine40 hash (l2.eval hash) (r2.eval hash)) = false := by
    simp [heval]
  rw [h1] at hnone
  simp only [Bool.false_eq_true, ↓reduceIte] at hnone
  split at hnone
  · cases hnone
  · rename_i hsame
    have hL : l1.eval hash = l2.eval hash := by
      simp only [Bool.or_eq_true, bne_iff_ne, not_or, Decidable.not_not] at hsame
      exact hsame.1
    have hR : r1.eval hash = r2.eval hash := by
      simp only [Bool.or_eq_true, bne_iff_ne, not_or, Decidable.not_not] at hsame
      exact hsame.2
    cases hfcL : findTreeCollision40 hash l1 l2 with
    | some _ => rw [hfcL] at hnone; cases hnone
    | none =>
      rw [hfcL] at hnone
      exact ⟨hL, hR, rfl, hnone⟩

private theorem eval_branch_zero_none {hash : ByteArray → ByteArray} {l1 r1 : CompactTree40} {d : Nat}
    (heval : combine40 hash (l1.eval hash) (r1.eval hash) =
      combine40 hash (zeroRoot40 hash d) (zeroRoot40 hash d))
    (hnone : findTreeCollision40 hash (.branch l1 r1) (.zeroSubtree (d + 1)) = none) :
    l1.eval hash = zeroRoot40 hash d ∧ r1.eval hash = zeroRoot40 hash d ∧
    findTreeCollision40 hash l1 (.zeroSubtree d) = none ∧
    findTreeCollision40 hash r1 (.zeroSubtree d) = none := by
  unfold findTreeCollision40 at hnone
  dsimp only at hnone
  have h1 : (combine40 hash (l1.eval hash) (r1.eval hash) !=
      combine40 hash (zeroRoot40 hash d) (zeroRoot40 hash d)) = false := by
    simp [heval]
  rw [h1] at hnone
  simp only [Bool.false_eq_true, ↓reduceIte] at hnone
  split at hnone
  · cases hnone
  · rename_i hsame
    have hL : l1.eval hash = zeroRoot40 hash d := by
      simp only [Bool.or_eq_true, bne_iff_ne, not_or, Decidable.not_not] at hsame
      exact hsame.1
    have hR : r1.eval hash = zeroRoot40 hash d := by
      simp only [Bool.or_eq_true, bne_iff_ne, not_or, Decidable.not_not] at hsame
      exact hsame.2
    cases hfcL : findTreeCollision40 hash l1 (.zeroSubtree d) with
    | some _ => rw [hfcL] at hnone; cases hnone
    | none =>
      rw [hfcL] at hnone
      exact ⟨hL, hR, rfl, hnone⟩

private theorem eval_zero_branch_none {hash : ByteArray → ByteArray} {d : Nat} {l2 r2 : CompactTree40}
    (heval : combine40 hash (zeroRoot40 hash d) (zeroRoot40 hash d) =
      combine40 hash (l2.eval hash) (r2.eval hash))
    (hnone : findTreeCollision40 hash (.zeroSubtree (d + 1)) (.branch l2 r2) = none) :
    zeroRoot40 hash d = l2.eval hash ∧ zeroRoot40 hash d = r2.eval hash ∧
    findTreeCollision40 hash (.zeroSubtree d) l2 = none ∧
    findTreeCollision40 hash (.zeroSubtree d) r2 = none := by
  unfold findTreeCollision40 at hnone
  dsimp only at hnone
  have h1 : (combine40 hash (zeroRoot40 hash d) (zeroRoot40 hash d) !=
      combine40 hash (l2.eval hash) (r2.eval hash)) = false := by
    simp [heval]
  rw [h1] at hnone
  simp only [Bool.false_eq_true, ↓reduceIte] at hnone
  split at hnone
  · cases hnone
  · rename_i hsame
    have hL : zeroRoot40 hash d = l2.eval hash := by
      simp only [Bool.or_eq_true, bne_iff_ne, not_or, Decidable.not_not] at hsame
      exact hsame.1
    have hR : zeroRoot40 hash d = r2.eval hash := by
      simp only [Bool.or_eq_true, bne_iff_ne, not_or, Decidable.not_not] at hsame
      exact hsame.2
    cases hfcL : findTreeCollision40 hash (.zeroSubtree d) l2 with
    | some _ => rw [hfcL] at hnone; cases hnone
    | none =>
      rw [hfcL] at hnone
      exact ⟨hL, hR, rfl, hnone⟩

/-- **Completeness for bounded trees**: if two bounded compact trees of the same depth have
equal roots and `findTreeCollision40` returns `none`, then every padded leaf is equal. -/
theorem findTreeCollision40_bounded_none {hash : ByteArray → ByteArray}
    (c1 c2 : Array Bytes) (d offset : Nat)
    (heval : (buildBoundedTree40 c1 d offset).eval hash =
      (buildBoundedTree40 c2 d offset).eval hash)
    (hnone : findTreeCollision40 hash (buildBoundedTree40 c1 d offset)
      (buildBoundedTree40 c2 d offset) = none) :
    ∀ i < 2 ^ d, padded zeroNode40 c1 (offset + i) = padded zeroNode40 c2 (offset + i) := by
  induction d generalizing offset with
  | zero =>
    intro i hi
    have hi0 : i = 0 := by omega
    subst hi0
    have e1 := buildBoundedTree40_eval hash c1 0 offset
    have e2 := buildBoundedTree40_eval hash c2 0 offset
    rw [subtreeRoot_zero] at e1 e2
    rw [← e1, ← e2]
    exact heval
  | succ d ih =>
    unfold buildBoundedTree40 at heval hnone
    by_cases h1 : c1.size ≤ offset
    · by_cases h2 : c2.size ≤ offset
      · intro i _
        simp only [padded, Array.getElem?_eq_none (by omega : c1.size ≤ offset + i),
          Array.getElem?_eq_none (by omega : c2.size ≤ offset + i)]
      · simp only [h1, h2, ↓reduceIte] at heval hnone
        have ⟨hL, hR, hfcL, hfcR⟩ := eval_zero_branch_none heval hnone
        have hz1 : buildBoundedTree40 c1 d offset = .zeroSubtree d := by
          unfold buildBoundedTree40; simp [h1]
        have hz2 : buildBoundedTree40 c1 d (offset + 2 ^ d) = .zeroSubtree d := by
          unfold buildBoundedTree40; simp [Nat.le_trans h1 (Nat.le_add_right _ _)]
        intro i hi
        by_cases hil : i < 2 ^ d
        · exact ih offset (by rw [hz1]; exact hL) (by rw [hz1]; exact hfcL) i hil
        · have hir : i - 2 ^ d < 2 ^ d := by rw [Nat.pow_succ] at hi; omega
          have := ih (offset + 2 ^ d) (by rw [hz2]; exact hR) (by rw [hz2]; exact hfcR) (i - 2 ^ d) hir
          have hidx : offset + 2 ^ d + (i - 2 ^ d) = offset + i := by omega
          simpa [hidx] using this
    · by_cases h2 : c2.size ≤ offset
      · simp only [h1, h2, ↓reduceIte] at heval hnone
        have ⟨hL, hR, hfcL, hfcR⟩ := eval_branch_zero_none heval hnone
        have hz1 : buildBoundedTree40 c2 d offset = .zeroSubtree d := by
          unfold buildBoundedTree40; simp [h2]
        have hz2 : buildBoundedTree40 c2 d (offset + 2 ^ d) = .zeroSubtree d := by
          unfold buildBoundedTree40; simp [Nat.le_trans h2 (Nat.le_add_right _ _)]
        intro i hi
        by_cases hil : i < 2 ^ d
        · exact ih offset (by rw [hz1]; exact hL) (by rw [hz1]; exact hfcL) i hil
        · have hir : i - 2 ^ d < 2 ^ d := by rw [Nat.pow_succ] at hi; omega
          have := ih (offset + 2 ^ d) (by rw [hz2]; exact hR) (by rw [hz2]; exact hfcR) (i - 2 ^ d) hir
          have hidx : offset + 2 ^ d + (i - 2 ^ d) = offset + i := by omega
          simpa [hidx] using this
      · simp only [h1, h2, ↓reduceIte] at heval hnone
        have ⟨hL, hR, hfcL, hfcR⟩ := eval_branch_none heval hnone
        intro i hi
        by_cases hil : i < 2 ^ d
        · exact ih offset hL hfcL i hil
        · have hir : i - 2 ^ d < 2 ^ d := by rw [Nat.pow_succ] at hi; omega
          have := ih (offset + 2 ^ d) hR hfcR (i - 2 ^ d) hir
          have hidx : offset + 2 ^ d + (i - 2 ^ d) = offset + i := by omega
          simpa [hidx] using this

/-- Build a compact EIP-7916 progressive tree for `chunks` starting at `level`. -/
def buildProgressiveTree40 (chunks : List Bytes) (level : Nat := 0) : CompactTree40 :=
  if chunks.isEmpty then .leaf zeroNode40
  else
    let width := 4 ^ level
    .branch (buildBoundedTree40 (chunks.take width).toArray (depthFor width) 0)
            (buildProgressiveTree40 (chunks.drop width) (level + 1))
termination_by chunks.length
decreasing_by
  have positive : 0 < 4 ^ level := Nat.pos_of_neZero _
  have nonempty : 0 < chunks.length := by cases chunks <;> simp_all
  simp only [List.length_drop]
  omega

theorem buildProgressiveTree40_wellSized (chunks : List Bytes)
    (hchunks : ∀ c ∈ chunks, c.size = 40) (level : Nat := 0) :
    (buildProgressiveTree40 chunks level).wellSized := by
  unfold buildProgressiveTree40
  split
  · exact zeroNode40_size
  · refine ⟨buildBoundedTree40_wellSized _ ?_ _ _,
      buildProgressiveTree40_wellSized (chunks.drop (4 ^ level))
        (fun c hc => hchunks c (List.mem_of_mem_drop hc)) (level + 1)⟩
    intro c hc
    have hc' : c ∈ chunks.take (4 ^ level) := by simpa using hc
    exact hchunks c (List.mem_of_mem_take hc')
termination_by chunks.length
decreasing_by
  have positive : 0 < 4 ^ level := Nat.pos_of_neZero _
  have nonempty : 0 < chunks.length := by cases chunks <;> simp_all
  simp only [List.length_drop]
  omega

theorem buildProgressiveTree40_eval (hash : ByteArray → ByteArray) (chunks : List Bytes)
    (level : Nat := 0) :
    (buildProgressiveTree40 chunks level).eval hash =
      progressiveRoot (combine40 hash) zeroNode40 chunks level := by
  unfold buildProgressiveTree40
  rw [progressiveRoot_unfold]
  split
  · rfl
  · simp only [CompactTree40.eval]
    rw [buildBoundedTree40_eval, buildProgressiveTree40_eval hash (chunks.drop (4 ^ level)) (level + 1)]
    congr 1
    apply subtreeRoot_congr
    intro i _
    simp
termination_by chunks.length
decreasing_by
  have positive : 0 < 4 ^ level := Nat.pos_of_neZero _
  have nonempty : 0 < chunks.length := by cases chunks <;> simp_all
  simp only [List.length_drop]
  omega

/-- **Completeness for progressive trees**: two equal-length chunk lists with equal
progressive roots and no tree collision are equal list-for-list. -/
theorem findTreeCollision40_progressive_none {hash : ByteArray → ByteArray} :
    ∀ (c1 c2 : List Bytes) (level : Nat), c1.length = c2.length →
      (buildProgressiveTree40 c1 level).eval hash =
        (buildProgressiveTree40 c2 level).eval hash →
      findTreeCollision40 hash (buildProgressiveTree40 c1 level)
        (buildProgressiveTree40 c2 level) = none → c1 = c2
  | [], [], _, _, _, _ => rfl
  | [], _ :: _, _, hlen, _, _ => by simp at hlen
  | _ :: _, [], _, hlen, _, _ => by simp at hlen
  | x1 :: xs1, x2 :: xs2, level, hlen, heval, hnone => by
      let w := 4 ^ level
      have hbt1 : buildProgressiveTree40 (x1 :: xs1) level =
          .branch (buildBoundedTree40 ((x1 :: xs1).take w).toArray (depthFor w) 0)
                  (buildProgressiveTree40 ((x1 :: xs1).drop w) (level + 1)) := by
        conv => lhs; unfold buildProgressiveTree40
        rfl
      have hbt2 : buildProgressiveTree40 (x2 :: xs2) level =
          .branch (buildBoundedTree40 ((x2 :: xs2).take w).toArray (depthFor w) 0)
                  (buildProgressiveTree40 ((x2 :: xs2).drop w) (level + 1)) := by
        conv => lhs; unfold buildProgressiveTree40
        rfl
      rw [hbt1, hbt2] at heval hnone
      have ⟨hL, hR, hfcL, hfcR⟩ := eval_branch_none heval hnone
      have htake_eq : (x1 :: xs1).take w = (x2 :: xs2).take w := by
        have hpads := findTreeCollision40_bounded_none _ _ (depthFor w) 0 hL hfcL
        have htlen : ((x1 :: xs1).take w).length = ((x2 :: xs2).take w).length := by
          simp [hlen]
        apply List.ext_getElem htlen
        intro i hi1 hi2
        have hiw : i < 2 ^ depthFor w := by
          have hw1 : i < w := by
            have := List.length_take_le w (x1 :: xs1)
            omega
          exact Nat.lt_of_lt_of_le hw1 (le_two_pow_depthFor w)
        have hpi := hpads i hiw
        simp only [Nat.zero_add, padded, getElem?_pos, List.size_toArray, hi1, hi2,
          Option.getD_some, List.getElem_toArray] at hpi
        exact hpi
      have hdrop_eq : (x1 :: xs1).drop w = (x2 :: xs2).drop w :=
        findTreeCollision40_progressive_none ((x1 :: xs1).drop w) ((x2 :: xs2).drop w)
          (level + 1) (by simp [hlen]) hR hfcR
      rw [← List.take_append_drop w (x1 :: xs1), ← List.take_append_drop w (x2 :: xs2),
          htake_eq, hdrop_eq]
termination_by c1 _ _ => c1.length
decreasing_by
  have positive : 0 < 4 ^ level := Nat.pos_of_neZero _
  simp only [List.length_drop, List.length_cons]
  exact Nat.sub_lt (Nat.succ_pos _) positive

/-- Single-step unfolding equation for `findTreeCollision40` on two branches. -/
theorem findTreeCollision40_branch (hash : ByteArray → ByteArray) (l1 r1 l2 r2 : CompactTree40) :
    findTreeCollision40 hash (.branch l1 r1) (.branch l2 r2) =
      let lv1 := l1.eval hash
      let rv1 := r1.eval hash
      let lv2 := l2.eval hash
      let rv2 := r2.eval hash
      if combine40 hash lv1 rv1 != combine40 hash lv2 rv2 then none
      else if lv1 != lv2 || rv1 != rv2 then
        some (lv1 ++ rv1, lv2 ++ rv2)
      else
        match findTreeCollision40 hash l1 l2 with
        | some col => some col
        | none => findTreeCollision40 hash r1 r2 := by
  conv => lhs; unfold findTreeCollision40

end EthLib.Serialization.Ssz
