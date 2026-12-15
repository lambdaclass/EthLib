module

public import EthLib.Cryptography.Proofs.Hash.Keccak320
public import EthLib.Serialization.Proofs.Ssz.Codec.CompactTree40
public import EthLib.Serialization.Proofs.Ssz.Codec.BindingChildren
public import EthLib.Serialization.Proofs.Ssz.Codec.BindingLayoutInjectivity
public import EthLib.Serialization.Proofs.Ssz.Codec.BindingShape
public import EthLib.Serialization.Proofs.Ssz.Codec.Canonicality
public import EthLib.Serialization.Proofs.Ssz.Codec.DecodeFits
public import EthLib.Serialization.Proofs.Ssz.Codec.RootDomain

/-!
# SSZ-40 Constructive Collision Resistance (Both `padded32` and `packed40`)

Proves end-to-end constructive collision resistance for 40-byte SSZ Merkleization
across all 13 SSZ `Desc` types, both leaf-packing modes (`padded32` and `packed40`),
and any 40-byte hash function `hash` (instantiated concretely to FIPS 202
`SHAKE256-320` and legacy `Keccak-320`):

1. `hashTreeRoot40_total`: totality and 40-byte output width on all well-formed,
   admissible values (`shape.wellFormed = .ok ()`, `Fits shape v`).
2. `merkleLayout40_injective`: unhashed SSZ-40 layouts uniquely determine admissible,
   commitment-sized values for both `padded32` and `packed40`.
3. `extractValueCollision40` / `extractBytesCollision40`: constructive executable 80-byte
   collision extractors over values and canonical SSZ byte encodings.
4. `hashTreeRoot40_binding`: equal 40-byte roots imply `left = right` OR an explicit
   80-byte collision `(a, b)` returned by `extractValueCollision40`.
5. `deserialize_hashTreeRoot40_binding`: distinct canonical SSZ byte encodings with
   equal 40-byte roots constructively yield an explicit 80-byte collision.
6. Nonvacuity (`decide +kernel`): instantiating `hash` to the all-zero 40-byte
   function explicitly extracts a verified 80-byte collision for both packing modes.
-/

@[expose] public section

namespace EthLib.Serialization.Ssz

open EthLib.Cryptography.Hash.Keccak (shake256_320Bytes keccak320Bytes
  shake256_320Bytes_size keccak320Bytes_size)

/-! ## Helper lemmas -/

private theorem chunksForBytes40_mono (mode : PackingMode) {a b : Nat} (h : a ≤ b) :
    chunksForBytes40 mode a ≤ chunksForBytes40 mode b := by
  unfold chunksForBytes40
  exact Nat.div_le_div_right (by omega)

private theorem chunksForBits40_mono (mode : PackingMode) {a b : Nat} (h : a ≤ b) :
    chunksForBits40 mode a ≤ chunksForBits40 mode b := by
  unfold chunksForBits40
  exact Nat.div_le_div_right (by omega)

private theorem basic_fixedSize {shape : Desc} (h : shape.isBasic = true) :
    ∃ w, shape.fixedSize = some w := by
  cases shape <;> simp [Desc.isBasic] at h
  · exact ⟨1, rfl⟩
  · exact ⟨_, rfl⟩

private theorem mapM_except_length {α β ε : Type} {f : α → Except ε β} :
    ∀ (xs : List α) (ys : List β), xs.mapM (m := Except ε) f = .ok ys → ys.length = xs.length
  | [], ys, h => by
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at h
    subst h; rfl
  | x :: xs, ys, h => by
    simp only [List.mapM_cons, Bind.bind, Except.bind, pure, Except.pure] at h
    cases hx : f x with
    | error e => simp [hx] at h
    | ok y =>
      cases hxs : xs.mapM (m := Except ε) f with
      | error e => simp [hx, hxs] at h
      | ok ys' =>
        simp only [hx, hxs, Except.ok.injEq] at h
        subst h
        simp [mapM_except_length xs ys' hxs]

private theorem placeSlots_len : ∀ (act : List Bool) (fs : List (Desc × Value))
    (res : List (Option (Desc × Value))), placeSlots act fs = .ok res → res.length = act.length
  | [], [], res, h => by cases h; rfl
  | [], _ :: _, _, h => by cases h
  | false :: act, fs, res, h => by
    simp only [placeSlots, Bind.bind, Except.bind, pure, Except.pure] at h
    cases hr : placeSlots act fs with
    | error e => simp [hr] at h
    | ok rest =>
      simp only [hr, Except.ok.injEq] at h; subst h
      simp [placeSlots_len act fs rest hr]
  | true :: act, [], _, h => by cases h
  | true :: act, f :: fs, res, h => by
    simp only [placeSlots, Bind.bind, Except.bind, pure, Except.pure] at h
    cases hr : placeSlots act fs with
    | error e => simp [hr] at h
    | ok rest =>
      simp only [hr, Except.ok.injEq] at h; subst h
      simp [placeSlots_len act fs rest hr]

/-! ## Bridge between `merkleLayout40` and 32-byte `merkleLayout` for nested types -/

private theorem lengthWord_ok_of_lt {n : Nat} (hn : n < 2 ^ 256) :
    lengthWord n = .ok (uintBytes bytesPerChunk n) := by
  have h : ¬ (2 ^ bitsPerChunk ≤ n) := by
    rw [show bitsPerChunk = 256 from rfl]
    omega
  unfold lengthWord
  simp [h, pure, Except.pure]

private theorem activeFieldsWord_ok_of_le {active : List Bool} (h : active.length ≤ 256) :
    activeFieldsWord active = .ok (packBits active.toArray bytesPerChunk) := by
  have hle : ¬ (bitsPerChunk < active.length) := by
    have : bitsPerChunk = 256 := rfl
    omega
  unfold activeFieldsWord
  simp [hle, pure, Except.pure]

private theorem progressiveContainer_active_le {active : List Bool} {names : List String}
    {fields : List Desc}
    (sound : (Desc.progressiveContainer active names fields).wellFormed = .ok ()) :
    active.length ≤ 256 := by
  unfold Desc.wellFormed at sound
  by_cases h1 : active.isEmpty = true
  · simp [h1, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at sound
  · simp only [h1] at sound
    by_cases h2 : (active.getLast? == some false) = true
    · simp [h2, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at sound
    · simp only [h2] at sound
      by_cases h3 : active.length > maxActiveFields
      · simp [h3, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at sound
      · have hmax : maxActiveFields = 256 := rfl
        omega

private theorem merkleLayout_of_merkleLayout40_nested {mode : PackingMode}
    {shape : Desc} {value : Value} {slots : List (Option (Desc × Value))}
    {lim : Option Nat} {mx : Option Bytes}
    (sound : shape.wellFormed = .ok ()) (sized : CommitmentSized shape value)
    (h40 : merkleLayout40 mode shape value = .ok ⟨.nested slots, lim, mx⟩) :
    ∃ mx32, merkleLayout shape value = .ok ⟨.nested slots, lim, mx32⟩ ∧
      mx = mx32.map lift40 := by
  cases shape with
  | bool =>
    unfold merkleLayout40 fixedLeaf40 at h40
    cases hs : serialize .bool value <;> simp [hs, MerkleLayout.packing] at h40
  | uint w =>
    unfold merkleLayout40 fixedLeaf40 at h40
    cases hs : serialize (.uint w) value <;> simp [hs, MerkleLayout.packing] at h40
  | byteVector len =>
    cases value <;> simp only [merkleLayout40] at h40
    all_goals try cases h40
    split at h40 <;> simp [MerkleLayout.packing] at h40
  | byteList lim' =>
    cases value <;> simp only [merkleLayout40] at h40
    all_goals try cases h40
    split at h40 <;> simp [MerkleLayout.packing] at h40
  | bitVector len =>
    cases value <;> simp only [merkleLayout40] at h40
    all_goals try cases h40
    split at h40 <;> simp [MerkleLayout.packing] at h40
  | bitList lim' =>
    cases value <;> simp only [merkleLayout40] at h40
    all_goals try cases h40
    split at h40 <;> simp [MerkleLayout.packing] at h40
  | progressiveBitList lim' =>
    cases value <;> simp only [merkleLayout40] at h40
    all_goals try cases h40
    rename_i bs
    cases hb : boundCheck lim' bs.size <;> simp [hb, MerkleLayout.packing] at h40
  | vector elem len =>
    cases value <;> simp only [merkleLayout40] at h40
    all_goals try cases h40
    rename_i elems
    split at h40
    · cases h40
    · rename_i hlen
      unfold sequenceLayout40 at h40
      split at h40
      · cases hse : serializeEach elem elems <;> simp [hse, MerkleLayout.packing] at h40
      · rename_i hnb
        simp only [MerkleLayout.nesting, Except.ok.injEq, MerkleLayout.mk.injEq,
          Leaves.nested.injEq] at h40
        obtain ⟨rfl, rfl, rfl⟩ := h40
        refine ⟨none, ?_, rfl⟩
        simp [merkleLayout, sequenceLayout, hlen, hnb, MerkleLayout.nesting, pure, Except.pure]
  | list elem lim' =>
    cases value <;> simp only [merkleLayout40] at h40
    all_goals try cases h40
    rename_i elems
    split at h40
    · cases h40
    · rename_i hlen
      unfold sequenceLayout40 at h40
      split at h40
      · cases hse : serializeEach elem elems <;> simp [hse, MerkleLayout.packing] at h40
      · rename_i hnb
        simp only [MerkleLayout.nesting, Except.ok.injEq, MerkleLayout.mk.injEq,
          Leaves.nested.injEq] at h40
        obtain ⟨rfl, rfl, rfl⟩ := h40
        cases sized with | list hcnt _ =>
        refine ⟨some (uintBytes bytesPerChunk elems.length), ?_, rfl⟩
        simp [merkleLayout, sequenceLayout, hlen, hnb, lengthWord_ok_of_lt hcnt,
          MerkleLayout.nesting, Bind.bind, Except.bind, pure, Except.pure]
  | progressiveList elem lim' =>
    cases value <;> simp only [merkleLayout40] at h40
    all_goals try cases h40
    rename_i elems
    cases hb : boundCheck lim' elems.length with
    | error e => simp [hb] at h40
    | ok _ =>
      simp only [hb] at h40
      unfold sequenceLayout40 at h40
      split at h40
      · cases hse : serializeEach elem elems <;> simp [hse, MerkleLayout.packing] at h40
      · rename_i hnb
        simp only [MerkleLayout.nesting, Except.ok.injEq, MerkleLayout.mk.injEq,
          Leaves.nested.injEq] at h40
        obtain ⟨rfl, rfl, rfl⟩ := h40
        cases sized with | progressiveList hcnt _ =>
        refine ⟨some (uintBytes bytesPerChunk elems.length), ?_, rfl⟩
        simp [merkleLayout, sequenceLayout, hb, hnb, lengthWord_ok_of_lt hcnt,
          MerkleLayout.nesting, Bind.bind, Except.bind, pure, Except.pure]
  | container names fields =>
    cases value <;> simp only [merkleLayout40] at h40
    all_goals try cases h40
    rename_i vals
    split at h40
    · cases h40
    · rename_i hlen
      simp only [MerkleLayout.nesting, Except.ok.injEq, MerkleLayout.mk.injEq,
        Leaves.nested.injEq] at h40
      obtain ⟨rfl, rfl, rfl⟩ := h40
      refine ⟨none, ?_, rfl⟩
      simp [merkleLayout, hlen, MerkleLayout.nesting, pure, Except.pure]
  | progressiveContainer active names fields =>
    cases value <;> simp only [merkleLayout40] at h40
    all_goals try cases h40
    rename_i vals
    cases hsl : layoutSlots active fields vals with
    | error e => simp [hsl] at h40
    | ok s =>
      simp only [hsl, MerkleLayout.nesting, Except.ok.injEq, MerkleLayout.mk.injEq,
        Leaves.nested.injEq] at h40
      obtain ⟨rfl, rfl, rfl⟩ := h40
      have haf : active.length ≤ 256 := progressiveContainer_active_le sound
      refine ⟨some (packBits active.toArray bytesPerChunk), ?_, rfl⟩
      simp [merkleLayout, hsl, activeFieldsWord_ok_of_le haf,
        MerkleLayout.nesting, Bind.bind, Except.bind, pure, Except.pure]
  | compatibleUnion selectors options =>
    cases value <;> simp only [merkleLayout40] at h40
    all_goals try cases h40
    rename_i sel data
    cases hlu : lookupOption selectors options sel with
    | error e => simp [hlu] at h40
    | ok chosen =>
      simp only [hlu, selectorWord40] at h40
      cases hcs : checkSelector sel with
      | error e => simp [hcs] at h40
      | ok _ =>
        simp only [hcs, MerkleLayout.nesting, Except.ok.injEq, MerkleLayout.mk.injEq,
          Leaves.nested.injEq] at h40
        obtain ⟨rfl, rfl, rfl⟩ := h40
        have hsel_lt : sel < 2 ^ 256 := by
          unfold checkSelector minSelector maxSelector at hcs
          split at hcs
          · omega
          · cases hcs
        refine ⟨some (uintBytes bytesPerChunk sel), ?_, rfl⟩
        simp [merkleLayout, hlu, selectorWord, hcs, lengthWord_ok_of_lt hsel_lt,
          MerkleLayout.nesting, Bind.bind, Except.bind, pure, Except.pure]

/-- Every packed chunk in a `merkleLayout40` has size 40, and every mixin word has size 40. -/
theorem merkleLayout40_widths {mode : PackingMode} {shape : Desc} {value : Value}
    {layout : MerkleLayout} (h : merkleLayout40 mode shape value = .ok layout) :
    (∀ chunks, layout.leaves = .packed chunks → ∀ c ∈ chunks, c.size = 40) ∧
    (∀ w, layout.mixin = some w → w.size = 40) := by
  cases shape with
  | bool =>
    unfold merkleLayout40 fixedLeaf40 at h
    cases hs : serialize .bool value with
    | error e => simp [hs] at h
    | ok bs =>
      simp only [hs, MerkleLayout.packing, Except.ok.injEq] at h; subst h
      exact ⟨fun _ h' c hc => by cases h'; exact packBytes40_chunk_size mode bs hc,
             fun _ h' => by cases h'⟩
  | uint w =>
    unfold merkleLayout40 fixedLeaf40 at h
    cases hs : serialize (.uint w) value with
    | error e => simp [hs] at h
    | ok bs =>
      simp only [hs, MerkleLayout.packing, Except.ok.injEq] at h; subst h
      exact ⟨fun _ h' c hc => by cases h'; exact packBytes40_chunk_size mode bs hc,
             fun _ h' => by cases h'⟩
  | byteVector len =>
    cases value <;> simp only [merkleLayout40] at h
    all_goals try cases h
    rename_i bs
    split at h
    · cases h
    · simp only [MerkleLayout.packing, Except.ok.injEq] at h; subst h
      exact ⟨fun _ h' c hc => by cases h'; exact packBytes40_chunk_size mode bs hc,
             fun _ h' => by cases h'⟩
  | byteList lim =>
    cases value <;> simp only [merkleLayout40] at h
    all_goals try cases h
    rename_i bs
    split at h
    · cases h
    · simp only [MerkleLayout.packing, Except.ok.injEq] at h; subst h
      exact ⟨fun _ h' c hc => by cases h'; exact packBytes40_chunk_size mode bs hc,
             fun w hw => by rw [← Option.some.inj hw]; exact lengthWord40_size bs.size⟩
  | bitVector len =>
    cases value <;> simp only [merkleLayout40] at h
    all_goals try cases h
    rename_i bs
    split at h
    · cases h
    · simp only [MerkleLayout.packing, Except.ok.injEq] at h; subst h
      exact ⟨fun _ h' c hc => by cases h'; exact packedBits40_chunk_size mode bs hc,
             fun _ h' => by cases h'⟩
  | bitList lim =>
    cases value <;> simp only [merkleLayout40] at h
    all_goals try cases h
    rename_i bs
    split at h
    · cases h
    · simp only [MerkleLayout.packing, Except.ok.injEq] at h; subst h
      exact ⟨fun _ h' c hc => by cases h'; exact packedBits40_chunk_size mode bs hc,
             fun w hw => by rw [← Option.some.inj hw]; exact lengthWord40_size bs.size⟩
  | progressiveBitList lim =>
    cases value <;> simp only [merkleLayout40] at h
    all_goals try cases h
    rename_i bs
    cases hb : boundCheck lim bs.size with
    | error e => simp [hb] at h
    | ok _ =>
      simp only [hb, MerkleLayout.packing, Except.ok.injEq] at h; subst h
      exact ⟨fun _ h' c hc => by cases h'; exact packedBits40_chunk_size mode bs hc,
             fun w hw => by rw [← Option.some.inj hw]; exact lengthWord40_size bs.size⟩
  | vector elem len =>
    cases value <;> simp only [merkleLayout40] at h
    all_goals try cases h
    rename_i elems
    split at h
    · cases h
    · unfold sequenceLayout40 at h
      split at h
      · cases hse : serializeEach elem elems with
        | error e => simp [hse] at h
        | ok ps =>
          simp only [hse, MerkleLayout.packing, Except.ok.injEq] at h; subst h
          exact ⟨fun _ h' c hc => by cases h'; exact packElements40_chunk_size mode ps hc,
                 fun _ h' => by cases h'⟩
      · simp only [MerkleLayout.nesting, Except.ok.injEq] at h; subst h
        exact ⟨fun _ h' => (by cases h'), fun _ h' => by cases h'⟩
  | list elem lim =>
    cases value <;> simp only [merkleLayout40] at h
    all_goals try cases h
    rename_i elems
    split at h
    · cases h
    · unfold sequenceLayout40 at h
      split at h
      · cases hse : serializeEach elem elems with
        | error e => simp [hse] at h
        | ok ps =>
          simp only [hse, MerkleLayout.packing, Except.ok.injEq] at h; subst h
          exact ⟨fun _ h' c hc => by cases h'; exact packElements40_chunk_size mode ps hc,
                 fun w hw => by rw [← Option.some.inj hw]; exact lengthWord40_size elems.length⟩
      · simp only [MerkleLayout.nesting, Except.ok.injEq] at h; subst h
        exact ⟨fun _ h' => (by cases h'), fun w hw => by rw [← Option.some.inj hw]; exact lengthWord40_size elems.length⟩
  | progressiveList elem lim =>
    cases value <;> simp only [merkleLayout40] at h
    all_goals try cases h
    rename_i elems
    cases hb : boundCheck lim elems.length with
    | error e => simp [hb] at h
    | ok _ =>
      simp only [hb] at h
      unfold sequenceLayout40 at h
      split at h
      · cases hse : serializeEach elem elems with
        | error e => simp [hse] at h
        | ok ps =>
          simp only [hse, MerkleLayout.packing, Except.ok.injEq] at h; subst h
          exact ⟨fun _ h' c hc => by cases h'; exact packElements40_chunk_size mode ps hc,
                 fun w hw => by rw [← Option.some.inj hw]; exact lengthWord40_size elems.length⟩
      · simp only [MerkleLayout.nesting, Except.ok.injEq] at h; subst h
        exact ⟨fun _ h' => (by cases h'), fun w hw => by rw [← Option.some.inj hw]; exact lengthWord40_size elems.length⟩
  | container names fields =>
    cases value <;> simp only [merkleLayout40] at h
    all_goals try cases h
    split at h
    · cases h
    · simp only [MerkleLayout.nesting, Except.ok.injEq] at h; subst h
      exact ⟨fun _ h' => (by cases h'), fun _ h' => by cases h'⟩
  | progressiveContainer active names fields =>
    cases value <;> simp only [merkleLayout40] at h
    all_goals try cases h
    rename_i vals
    cases hsl : layoutSlots active fields vals with
    | error e => simp [hsl] at h
    | ok s =>
      simp only [hsl, MerkleLayout.nesting, Except.ok.injEq] at h; subst h
      exact ⟨fun _ h' => (by cases h'), fun w hw => by rw [← Option.some.inj hw]; exact activeFieldsWord40_size active⟩
  | compatibleUnion selectors options =>
    cases value <;> simp only [merkleLayout40] at h
    all_goals try cases h
    rename_i sel data
    cases hlu : lookupOption selectors options sel with
    | error e => simp [hlu] at h
    | ok chosen =>
      simp only [hlu, selectorWord40] at h
      cases hcs : checkSelector sel with
      | error e => simp [hcs] at h
      | ok _ =>
        simp only [hcs, MerkleLayout.nesting, Except.ok.injEq] at h; subst h
        exact ⟨fun _ h' => (by cases h'), fun w hw => by rw [← Option.some.inj hw]; exact lengthWord40_size sel⟩

/-- Every well-formed, admissible value has a valid `merkleLayout40` whose leaf count
fits within its declared `limit`. -/
theorem merkleLayout40_exists (mode : PackingMode) {shape : Desc} {value : Value}
    (sound : shape.wellFormed = .ok ()) (fits : Fits shape value) :
    ∃ layout, merkleLayout40 mode shape value = .ok layout ∧
      (∀ cap, layout.limit = some cap → layout.leaves.count ≤ cap) := by
  cases fits with
  | bool b =>
    refine ⟨.packing (packBytes40 mode ⟨#[if b then 1 else 0]⟩)
      (some (packBytes40 mode ⟨#[if b then 1 else 0]⟩).size), ?_,
      fun cap hc => by simp [MerkleLayout.packing] at hc; subst hc; exact Nat.le_refl _⟩
    simp [merkleLayout40, fixedLeaf40, serialize]
  | uint hbound =>
    rename_i width n
    obtain ⟨l, hl, _⟩ := layout_exists (Fits.uint hbound) sound (CommitmentSized.uint width n)
    simp only [merkleLayout, fixedLeaf, Bind.bind, Except.bind, pure, Except.pure] at hl
    cases hs : serialize (.uint width) (.uint n) with
    | error e => simp [hs] at hl
    | ok bs =>
      refine ⟨.packing (packBytes40 mode bs) (some (packBytes40 mode bs).size), ?_,
        fun cap hc => by simp [MerkleLayout.packing] at hc; subst hc; exact Nat.le_refl _⟩
      simp [merkleLayout40, fixedLeaf40, hs]
  | byteVector hlen =>
    rename_i length data
    refine ⟨.packing (packBytes40 mode data) (some (packBytes40 mode data).size), ?_,
      fun cap hc => by simp [MerkleLayout.packing] at hc; subst hc; exact Nat.le_refl _⟩
    simp [merkleLayout40, hlen]
  | byteList hle =>
    rename_i limit data
    refine ⟨.packing (packBytes40 mode data) (some (chunksForBytes40 mode limit))
        (some (lengthWord40 data.size)), ?_, ?_⟩
    · have hngt : ¬ (data.size > limit) := by omega
      simp [merkleLayout40, hngt]
    · intro cap hc; cases hc
      simp only [MerkleLayout.packing, Leaves.count, packBytes40_size]
      exact chunksForBytes40_mono mode hle
  | bitVector hlen =>
    rename_i length data
    refine ⟨.packing (packedBits40 mode data) (some (chunksForBits40 mode length)), ?_, ?_⟩
    · simp [merkleLayout40, hlen]
    · intro cap hc; cases hc
      simp only [MerkleLayout.packing, Leaves.count, packedBits40_size, hlen]
      exact Nat.le_refl _
  | bitList hle =>
    rename_i limit data
    refine ⟨.packing (packedBits40 mode data) (some (chunksForBits40 mode limit))
        (some (lengthWord40 data.size)), ?_, ?_⟩
    · have hngt : ¬ (data.size > limit) := by omega
      simp [merkleLayout40, hngt]
    · intro cap hc; cases hc
      simp only [MerkleLayout.packing, Leaves.count, packedBits40_size]
      exact chunksForBits40_mono mode hle
  | progressiveBitList hwithin =>
    rename_i limit data
    refine ⟨.packing (packedBits40 mode data) none (some (lengthWord40 data.size)), ?_,
      fun _ hc => by cases hc⟩
    simp [merkleLayout40, boundCheck_of_withinBound limit data.size hwithin]
  | vector hlen heach =>
    rename_i element length values
    by_cases hbas : element.isBasic = true
    · obtain ⟨parts, hse, hsz⟩ := serializeEach_basic_size hbas values heach
      refine ⟨.packing (packElements40 mode parts)
        (some (chunksForBytes40 mode (length * element.itemLength))), ?_, ?_⟩
      · simp [merkleLayout40, sequenceLayout40, hlen, hbas, hse]
      · intro cap hc; cases hc
        simp only [MerkleLayout.packing, Leaves.count, packElements40, packBytes40_size, hsz, hlen]
        exact Nat.le_refl _
    · refine ⟨.nesting (values.map fun v => some (element, v)) (some length), ?_, ?_⟩
      · simp [merkleLayout40, sequenceLayout40, hlen, hbas]
      · intro cap hc; cases hc
        simp [MerkleLayout.nesting, Leaves.count, hlen]
  | list hle heach =>
    rename_i element limit values
    have hngt : ¬ (values.length > limit) := by omega
    by_cases hbas : element.isBasic = true
    · obtain ⟨parts, hse, hsz⟩ := serializeEach_basic_size hbas values heach
      refine ⟨.packing (packElements40 mode parts)
        (some (chunksForBytes40 mode (limit * element.itemLength)))
        (some (lengthWord40 values.length)), ?_, ?_⟩
      · simp [merkleLayout40, sequenceLayout40, hngt, hbas, hse]
      · intro cap hc; cases hc
        simp only [MerkleLayout.packing, Leaves.count, packElements40, packBytes40_size, hsz]
        exact chunksForBytes40_mono mode (Nat.mul_le_mul_right _ hle)
    · refine ⟨.nesting (values.map fun v => some (element, v)) (some limit)
        (some (lengthWord40 values.length)), ?_, ?_⟩
      · simp [merkleLayout40, sequenceLayout40, hngt, hbas]
      · intro cap hc; cases hc
        simp [MerkleLayout.nesting, Leaves.count, hle]
  | progressiveList hwithin heach =>
    rename_i element limit values
    have hbc := boundCheck_of_withinBound limit values.length hwithin
    by_cases hbas : element.isBasic = true
    · obtain ⟨parts, hse, _⟩ := serializeEach_basic_size hbas values heach
      refine ⟨.packing (packElements40 mode parts) none (some (lengthWord40 values.length)), ?_,
        fun _ hc => by cases hc⟩
      simp [merkleLayout40, sequenceLayout40, hbc, hbas, hse]
    · refine ⟨.nesting (values.map fun v => some (element, v)) none
        (some (lengthWord40 values.length)), ?_, fun _ hc => by cases hc⟩
      simp [merkleLayout40, sequenceLayout40, hbc, hbas]
  | container hlen heach =>
    rename_i names fields values
    refine ⟨.nesting ((fields.zip values).map some) (some fields.length), ?_, ?_⟩
    · simp [merkleLayout40, hlen]
    · intro cap hc; cases hc
      simp [MerkleLayout.nesting, Leaves.count, hlen]
  | progressiveContainer hlen heach =>
    rename_i active names fields values
    have hcnt := progressive_count sound
    obtain ⟨slots, hsl⟩ := placeSlots_exists active (fields.zip values) (by simp [hlen, hcnt])
    refine ⟨.nesting slots none (some (activeFieldsWord40 active)), ?_, fun _ hc => by cases hc⟩
    simp [merkleLayout40, layoutSlots, hlen, hcnt, hsl]
  | compatibleUnion hbound hnamed hinner =>
    rename_i selectors options sel option val
    refine ⟨.nesting [some (option, val)] (some 1) (some (lengthWord40 sel)), ?_, ?_⟩
    · simp [merkleLayout40, hnamed, selectorWord40, checkSelector_of_range hbound]
    · intro cap hc; cases hc
      simp [MerkleLayout.nesting, Leaves.count]

/-- **Totality & 40-byte output width**: for every well-formed type, admissible value,
packing mode, and 40-byte hash, `hashTreeRoot40At` succeeds with a 40-byte digest. -/
theorem hashTreeRoot40At_total (mode : PackingMode) (hash : ByteArray → ByteArray)
    (hw : Width40 hash) :
    ∀ (budget : Nat) {shape : Desc} {value : Value},
      shape.nesting ≤ budget → shape.wellFormed = .ok () → Fits shape value →
      CommitmentSized shape value →
      ∃ root, hashTreeRoot40At mode hash budget shape value = .ok root ∧ root.size = 40
  | 0, shape, _, hbud, _, _, _ => by
    have := Desc.nesting_pos shape
    omega
  | budget + 1, shape, value, hbud, sound, fits, sized => by
    obtain ⟨layout, hlay, hcap⟩ := merkleLayout40_exists mode sound fits
    have ⟨hpacked_w, _⟩ := merkleLayout40_widths hlay
    have hchunks : ∃ chunks, layoutChunks40At mode hash budget layout = .ok chunks ∧
        chunks.size = layout.leaves.count ∧ ∀ c ∈ chunks, c.size = 40 := by
      cases hlv : layout.leaves with
      | packed cs =>
        exact ⟨cs, by simp [layoutChunks40At, hlv], by simp [Leaves.count], hpacked_w cs hlv⟩
      | nested slots =>
        have hlay' : merkleLayout40 mode shape value =
            .ok ⟨.nested slots, layout.limit, layout.mixin⟩ := by
          cases layout; cases hlv; exact hlay
        obtain ⟨mx32, h32, _⟩ := merkleLayout_of_merkleLayout40_nested sound sized hlay'
        let f : Option (Desc × Value) → Except Err Bytes := fun slot =>
          match slot with
          | none => .ok zeroNode40
          | some (sh, v) => hashTreeRoot40At mode hash budget sh v
        have hmap : ∀ (ss : List (Option (Desc × Value))),
            (∀ s ∈ ss, s ∈ slots) →
            ∃ out, ss.mapM (m := Except Err) f = .ok out ∧
              out.length = ss.length ∧ ∀ c ∈ out, c.size = 40 := by
          intro ss hsub
          induction ss with
          | nil => exact ⟨[], rfl, rfl, fun _ h => by cases h⟩
          | cons s rest ih =>
            obtain ⟨outR, hR, hlenR, hwR⟩ := ih (fun x hx => hsub x (List.mem_cons_of_mem _ hx))
            cases s with
            | none =>
              refine ⟨zeroNode40 :: outR, ?_, by simp [hlenR], ?_⟩
              · simp [f, List.mapM_cons, hR, Bind.bind, Except.bind, pure, Except.pure]
              · intro c hc
                rcases List.mem_cons.mp hc with rfl | hmem
                · exact zeroNode40_size
                · exact hwR c hmem
            | some p =>
              obtain ⟨ch, cv⟩ := p
              have hmem : some (ch, cv) ∈ slots := hsub _ List.mem_cons_self
              have ⟨hcf, hcw⟩ := merkleLayout_child_fits sound fits sized h32 rfl hmem
              have hcs := merkleLayout_child_sized sized h32 rfl hmem
              have hcn := merkleLayout_child_nesting shape value _ h32 slots rfl ch cv hmem
              obtain ⟨r, hr, hrsz⟩ := hashTreeRoot40At_total mode hash hw budget (by omega) hcw hcf hcs
              refine ⟨r :: outR, ?_, by simp [hlenR], ?_⟩
              · simp [f, List.mapM_cons, hr, hR, Bind.bind, Except.bind, pure, Except.pure]
              · intro c hc
                rcases List.mem_cons.mp hc with rfl | hmem'
                · exact hrsz
                · exact hwR c hmem'
        obtain ⟨out, hout, hlen, hwout⟩ := hmap slots (fun _ h => h)
        refine ⟨out.toArray, ?_, hlen, fun c hc => hwout c (by simpa using hc)⟩
        simp only [layoutChunks40At, hlv]
        change (match slots.mapM (m := Except Err) f with
          | Except.error e => Except.error e | Except.ok cs => Except.ok cs.toArray) = .ok out.toArray
        rw [hout]
    obtain ⟨chunks, hch, hchsz, hchw⟩ := hchunks
    have htree : ∃ root, (match layout.limit with
        | none => Except.ok (merkleizeProgressive40 hash chunks.toList)
        | some cap => merkleizeBounded40 hash chunks (some cap)) = .ok root ∧ root.size = 40 := by
      cases hlim : layout.limit with
      | none =>
        refine ⟨merkleizeProgressive40 hash chunks.toList, rfl, ?_⟩
        rw [merkleizeProgressive40, ← buildProgressiveTree40_eval]
        exact CompactTree40.eval_size hw
          (buildProgressiveTree40_wellSized chunks.toList (fun c hc => hchw c (by simpa using hc)))
      | some cap =>
        have hle : chunks.size ≤ cap := by rw [hchsz]; exact hcap cap hlim
        have hnotlt : ¬ (cap < chunks.size) := by omega
        refine ⟨subtreeRoot (combine40 hash) (depthFor cap) (padded zeroNode40 chunks), ?_, ?_⟩
        · simp [merkleizeBounded40, hnotlt]
        · have hev := buildBoundedTree40_eval hash chunks (depthFor cap) 0
          simp only [Nat.zero_add] at hev
          rw [← hev]
          exact CompactTree40.eval_size hw (buildBoundedTree40_wellSized chunks hchw _ _)
    obtain ⟨troot, htroot, htsize⟩ := htree
    cases hmx : layout.mixin with
    | none =>
      refine ⟨troot, ?_, htsize⟩
      unfold hashTreeRoot40At
      simp only [hlay, hch]
      change (match (match layout.limit with | none => Except.ok (merkleizeProgressive40 hash chunks.toList) | some cap => merkleizeBounded40 hash chunks (some cap)) with | Except.error e => Except.error e | Except.ok root => match layout.mixin with | none => Except.ok root | some word => Except.ok (mixIn40 hash root word)) = _
      rw [htroot, hmx]
    | some word =>
      refine ⟨mixIn40 hash troot word, ?_, combine40_size hw troot word⟩
      unfold hashTreeRoot40At
      simp only [hlay, hch]
      change (match (match layout.limit with | none => Except.ok (merkleizeProgressive40 hash chunks.toList) | some cap => merkleizeBounded40 hash chunks (some cap)) with | Except.error e => Except.error e | Except.ok root => match layout.mixin with | none => Except.ok root | some word => Except.ok (mixIn40 hash root word)) = _
      rw [htroot, hmx]

theorem hashTreeRoot40_total (mode : PackingMode) (hash : ByteArray → ByteArray)
    (hw : Width40 hash) {shape : Desc} {value : Value}
    (sound : shape.wellFormed = .ok ()) (fits : Fits shape value)
    (sized : CommitmentSized shape value) :
    ∃ root, hashTreeRoot40 mode hash shape value = .ok root ∧ root.size = 40 :=
  hashTreeRoot40At_total mode hash hw shape.nesting (Nat.le_refl _) sound fits sized

/-! ## Injectivity of `merkleLayout40` for BOTH `padded32` and `packed40` -/

private theorem fixedLeaf40_injective {mode : PackingMode} {shape : Desc} {left right : Value}
    {layout : MerkleLayout} {w : Nat} (sound : shape.wellFormed = .ok ())
    (leftFits : Fits shape left) (rightFits : Fits shape right)
    (hfixed : shape.fixedSize = some w)
    (first : fixedLeaf40 mode shape left = .ok layout)
    (second : fixedLeaf40 mode shape right = .ok layout) : left = right := by
  unfold fixedLeaf40 at first second
  cases h1 : serialize shape left with
  | error e => simp [h1] at first
  | ok b1 =>
    cases h2 : serialize shape right with
    | error e => simp [h2] at second
    | ok b2 =>
      simp only [h1, h2, MerkleLayout.packing, Except.ok.injEq] at first second
      have hsame := first.trans second.symm
      have hchunks : packBytes40 mode b1 = packBytes40 mode b2 :=
        Leaves.packed.inj (congrArg MerkleLayout.leaves hsame)
      have hsz1 := serialize_size_of_wellFormed sound leftFits hfixed h1
      have hsz2 := serialize_size_of_wellFormed sound rightFits hfixed h2
      have hbs : b1 = b2 := packBytes40_injective mode (hsz1.trans hsz2.symm) hchunks
      have d1 := roundTrip_of_encoding sound h1
      have d2 := roundTrip_of_encoding sound h2
      rw [hbs] at d1
      exact Except.ok.inj (d1.symm.trans d2)

private theorem sequenceLayout40_injective {mode : PackingMode} {element : Desc}
    {left right : List Value} {positions : Option Nat} {mixin : Option Bytes}
    {layout : MerkleLayout} (sound : element.wellFormed = .ok ())
    (counts : left.length = right.length)
    (leftFits : ∀ v ∈ left, Fits element v) (rightFits : ∀ v ∈ right, Fits element v)
    (first : sequenceLayout40 mode element left positions mixin = .ok layout)
    (second : sequenceLayout40 mode element right positions mixin = .ok layout) :
    left = right := by
  unfold sequenceLayout40 at first second
  by_cases hbas : element.isBasic = true
  · simp only [hbas, ↓reduceIte] at first second
    cases h1 : serializeEach element left with
    | error e => simp [h1] at first
    | ok p1 =>
      cases h2 : serializeEach element right with
      | error e => simp [h2] at second
      | ok p2 =>
        simp only [h1, h2, MerkleLayout.packing, Except.ok.injEq] at first second
        have hsame := first.trans second.symm
        have hpacked : packElements40 mode p1 = packElements40 mode p2 :=
          Leaves.packed.inj (congrArg MerkleLayout.leaves hsame)
        obtain ⟨w, hw⟩ := basic_fixedSize hbas
        exact packElements40_injective mode sound hw counts leftFits rightFits h1 h2 hpacked
  · simp only [Bool.eq_false_iff.mpr hbas, Bool.false_eq_true, ↓reduceIte, MerkleLayout.nesting,
      Except.ok.injEq] at first second
    have hsame := first.trans second.symm
    have hentries := Leaves.nested.inj (congrArg MerkleLayout.leaves hsame)
    have hinv : ∀ (l : List Value),
        (l.map fun v => some (element, v)).filterMap (fun o => o.map Prod.snd) = l := by
      intro l; induction l with | nil => rfl | cons x xs ih => simp [ih]
    rw [← hinv left, ← hinv right, hentries]

/-- **Layout injectivity for BOTH `padded32` and `packed40`**: an unhashed SSZ-40 layout
uniquely determines an admissible, commitment-sized value of its declared type. -/
theorem merkleLayout40_injective {mode : PackingMode} {shape : Desc} {left right : Value}
    {layout : MerkleLayout} (sound : shape.wellFormed = .ok ())
    (leftFits : Fits shape left) (rightFits : Fits shape right)
    (leftSized : CommitmentSized shape left) (rightSized : CommitmentSized shape right)
    (first : merkleLayout40 mode shape left = .ok layout)
    (second : merkleLayout40 mode shape right = .ok layout) : left = right := by
  cases shape with
  | bool => exact fixedLeaf40_injective sound leftFits rightFits (w := 1) rfl first second
  | uint w => exact fixedLeaf40_injective sound leftFits rightFits (w := w) rfl first second
  | byteVector len =>
    cases leftFits with | byteVector hl =>
    cases rightFits with | byteVector hr =>
    simp only [merkleLayout40, hl, hr, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
      MerkleLayout.packing, Except.ok.injEq] at first second
    have hsame := first.trans second.symm
    have hpk := Leaves.packed.inj (congrArg MerkleLayout.leaves hsame)
    exact congrArg Value.bytes (packBytes40_injective mode (hl.trans hr.symm) hpk)
  | byteList lim =>
    cases leftFits with | @byteList _ dL hl =>
    cases rightFits with | @byteList _ dR hr =>
    cases leftSized with | byteList hsl =>
    cases rightSized with | byteList hsr =>
    have hnl : ¬ (dL.size > lim) := by omega
    have hnr : ¬ (dR.size > lim) := by omega
    simp only [merkleLayout40, hnl, hnr, ↓reduceIte, MerkleLayout.packing,
      Except.ok.injEq] at first second
    have hsame := first.trans second.symm
    have hlen := lengthWord40_injective hsl hsr (Option.some.inj (congrArg MerkleLayout.mixin hsame))
    have hpk := Leaves.packed.inj (congrArg MerkleLayout.leaves hsame)
    exact congrArg Value.bytes (packBytes40_injective mode hlen hpk)
  | bitVector len =>
    cases leftFits with | bitVector hl =>
    cases rightFits with | bitVector hr =>
    simp only [merkleLayout40, hl, hr, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
      MerkleLayout.packing, Except.ok.injEq] at first second
    have hsame := first.trans second.symm
    have hpk := Leaves.packed.inj (congrArg MerkleLayout.leaves hsame)
    exact congrArg Value.bits (packedBits40_injective mode (hl.trans hr.symm) hpk)
  | bitList lim =>
    cases leftFits with | @bitList _ dL hl =>
    cases rightFits with | @bitList _ dR hr =>
    cases leftSized with | bitList hsl =>
    cases rightSized with | bitList hsr =>
    have hnl : ¬ (dL.size > lim) := by omega
    have hnr : ¬ (dR.size > lim) := by omega
    simp only [merkleLayout40, hnl, hnr, ↓reduceIte, MerkleLayout.packing,
      Except.ok.injEq] at first second
    have hsame := first.trans second.symm
    have hlen := lengthWord40_injective hsl hsr (Option.some.inj (congrArg MerkleLayout.mixin hsame))
    have hpk := Leaves.packed.inj (congrArg MerkleLayout.leaves hsame)
    exact congrArg Value.bits (packedBits40_injective mode hlen hpk)
  | progressiveBitList lim =>
    cases leftFits with | progressiveBitList hl =>
    cases rightFits with | progressiveBitList hr =>
    cases leftSized with | progressiveBitList hsl =>
    cases rightSized with | progressiveBitList hsr =>
    simp only [merkleLayout40, boundCheck_of_withinBound _ _ hl, boundCheck_of_withinBound _ _ hr,
      MerkleLayout.packing, Except.ok.injEq] at first second
    have hsame := first.trans second.symm
    have hlen := lengthWord40_injective hsl hsr (Option.some.inj (congrArg MerkleLayout.mixin hsame))
    have hpk := Leaves.packed.inj (congrArg MerkleLayout.leaves hsame)
    exact congrArg Value.bits (packedBits40_injective mode hlen hpk)
  | vector elem len =>
    cases leftFits with | vector hl heachL =>
    cases rightFits with | vector hr heachR =>
    simp only [merkleLayout40, hl, hr, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at first second
    exact congrArg Value.seq (sequenceLayout40_injective (wellFormed_vector sound)
      (hl.trans hr.symm) heachL heachR first second)
  | list elem lim =>
    cases leftFits with | @list _ _ eL hl heachL =>
    cases rightFits with | @list _ _ eR hr heachR =>
    cases leftSized with | list hsl _ =>
    cases rightSized with | list hsr _ =>
    have hnl : ¬ (eL.length > lim) := by omega
    have hnr : ¬ (eR.length > lim) := by omega
    simp only [merkleLayout40, hnl, hnr, ↓reduceIte] at first second
    have hmx : layout.mixin = some (lengthWord40 eL.length) := by
      unfold sequenceLayout40 at first
      split at first
      · cases hse : serializeEach elem eL with
        | error e => simp [hse] at first
        | ok _ => simp only [hse, MerkleLayout.packing, Except.ok.injEq] at first; rw [← first]
      · simp only [MerkleLayout.nesting, Except.ok.injEq] at first; rw [← first]
    have hmx2 : layout.mixin = some (lengthWord40 eR.length) := by
      unfold sequenceLayout40 at second
      split at second
      · cases hse : serializeEach elem eR with
        | error e => simp [hse] at second
        | ok _ => simp only [hse, MerkleLayout.packing, Except.ok.injEq] at second; rw [← second]
      · simp only [MerkleLayout.nesting, Except.ok.injEq] at second; rw [← second]
    have hlen := lengthWord40_injective hsl hsr (Option.some.inj (hmx.symm.trans hmx2))
    rw [hlen] at first
    exact congrArg Value.seq (sequenceLayout40_injective (wellFormed_list sound)
      hlen heachL heachR first second)
  | progressiveList elem lim =>
    cases leftFits with | @progressiveList _ _ eL hl heachL =>
    cases rightFits with | @progressiveList _ _ eR hr heachR =>
    cases leftSized with | progressiveList hsl _ =>
    cases rightSized with | progressiveList hsr _ =>
    simp only [merkleLayout40, boundCheck_of_withinBound _ _ hl, boundCheck_of_withinBound _ _ hr] at first second
    have hmx : layout.mixin = some (lengthWord40 eL.length) := by
      unfold sequenceLayout40 at first
      split at first
      · cases hse : serializeEach elem eL with
        | error e => simp [hse] at first
        | ok _ => simp only [hse, MerkleLayout.packing, Except.ok.injEq] at first; rw [← first]
      · simp only [MerkleLayout.nesting, Except.ok.injEq] at first; rw [← first]
    have hmx2 : layout.mixin = some (lengthWord40 eR.length) := by
      unfold sequenceLayout40 at second
      split at second
      · cases hse : serializeEach elem eR with
        | error e => simp [hse] at second
        | ok _ => simp only [hse, MerkleLayout.packing, Except.ok.injEq] at second; rw [← second]
      · simp only [MerkleLayout.nesting, Except.ok.injEq] at second; rw [← second]
    have hlen := lengthWord40_injective hsl hsr (Option.some.inj (hmx.symm.trans hmx2))
    rw [hlen] at first
    exact congrArg Value.seq (sequenceLayout40_injective (wellFormed_progressiveList sound)
      hlen heachL heachR first second)
  | container names fields =>
    cases leftFits with | @container _ _ vL hl _ =>
    cases rightFits with | @container _ _ vR hr _ =>
    have hnl : (fields.length != vL.length) = false := by simp [hl]
    have hnr : (fields.length != vR.length) = false := by simp [hr]
    simp only [merkleLayout40, hnl, hnr, Bool.false_eq_true, ↓reduceIte, MerkleLayout.nesting, Except.ok.injEq] at first second
    have hsame := first.trans second.symm
    have hzip : fields.zip vL = fields.zip vR := by
      have hmap := Leaves.nested.inj (congrArg MerkleLayout.leaves hsame)
      simpa [List.filterMap_map] using congrArg (List.filterMap id) hmap
    have hvals := congrArg (List.map Prod.snd) hzip
    simp only [List.map_snd_zip (Nat.le_of_eq hl.symm), List.map_snd_zip (Nat.le_of_eq hr.symm)] at hvals
    exact congrArg Value.seq hvals
  | progressiveContainer active names fields =>
    cases leftFits with | @progressiveContainer _ _ _ vL hl hL' =>
    cases rightFits with | @progressiveContainer _ _ _ vR hr hR' =>
    simp only [merkleLayout40] at first second
    cases h1 : layoutSlots active fields vL with
    | error e => simp [h1] at first
    | ok s1 =>
      cases h2 : layoutSlots active fields vR with
      | error e => simp [h2] at second
      | ok s2 =>
        simp only [h1, h2, MerkleLayout.nesting, Except.ok.injEq] at first second
        have hs12 : s1 = s2 := Leaves.nested.inj (congrArg MerkleLayout.leaves (first.trans second.symm))
        have haf : active.length ≤ 256 := progressiveContainer_active_le sound
        have h32L : merkleLayout (.progressiveContainer active names fields) (.seq vL) =
            .ok (.nesting s1 none (some (packBits active.toArray bytesPerChunk))) := by
          simp [merkleLayout, h1, activeFieldsWord_ok_of_le haf,
            Bind.bind, Except.bind, pure, Except.pure]
        have h32R : merkleLayout (.progressiveContainer active names fields) (.seq vR) =
            .ok (.nesting s2 none (some (packBits active.toArray bytesPerChunk))) := by
          simp [merkleLayout, h2, activeFieldsWord_ok_of_le haf,
            Bind.bind, Except.bind, pure, Except.pure]
        rw [hs12] at h32L
        exact merkleLayout_injective sound (Fits.progressiveContainer hl hL')
          (Fits.progressiveContainer hr hR') leftSized rightSized h32L h32R
  | compatibleUnion selectors options =>
    cases leftFits with | @compatibleUnion _ _ selL optL valL hbL hnL hiL =>
    cases rightFits with | @compatibleUnion _ _ selR optR valR hbR hnR hiR =>
    have htop : maxSelector = 127 := rfl
    simp only [merkleLayout40, hnL, hnR, selectorWord40, checkSelector_of_range hbL,
      checkSelector_of_range hbR, MerkleLayout.nesting, Except.ok.injEq] at first second
    have hsame := first.trans second.symm
    have hsel := lengthWord40_injective (by omega : selL < 2 ^ 256) (by omega : selR < 2 ^ 256)
      (Option.some.inj (congrArg MerkleLayout.mixin hsame))
    have hentries := Leaves.nested.inj (congrArg MerkleLayout.leaves hsame)
    subst hsel
    cases (Prod.mk.inj (Option.some.inj (List.cons.inj hentries).1)).2
    rfl

/-! ## Compact executable value-level 80-byte collision extractor -/

/-- Build the compact tree for `layout` given its resolved 40-byte `chunks`. -/
def layoutCompactTree40 (layout : MerkleLayout) (chunks : Array Bytes) : CompactTree40 :=
  match layout.limit with
  | none => buildProgressiveTree40 chunks.toList 0
  | some cap => buildBoundedTree40 chunks (depthFor cap) 0

theorem layoutCompactTree40_wellSized (layout : MerkleLayout) (chunks : Array Bytes)
    (hchw : ∀ c ∈ chunks, c.size = 40) : (layoutCompactTree40 layout chunks).wellSized := by
  unfold layoutCompactTree40
  cases layout.limit with
  | none =>
    exact buildProgressiveTree40_wellSized chunks.toList (fun c hc => hchw c (by simpa using hc)) 0
  | some cap =>
    exact buildBoundedTree40_wellSized chunks hchw (depthFor cap) 0

/-- Search a pair of nested slot lists for the first 80-byte collision. -/
def findNestedCollision40 (rec : Desc → Value → Value → Option (ByteArray × ByteArray)) :
    List (Option (Desc × Value)) → List (Option (Desc × Value)) → Option (ByteArray × ByteArray)
  | some (s1, v1) :: r1, some (_, v2) :: r2 =>
    match rec s1 v1 v2 with
    | some col => some col
    | none => findNestedCollision40 rec r1 r2
  | none :: r1, none :: r2 => findNestedCollision40 rec r1 r2
  | _, _ => none

/-- Constructive executable 80-byte collision extractor for SSZ-40 values.
Uses `CompactTree40` at each tree level to avoid materializing empty zero subtrees
during top-level tree descent (child roots are evaluated directly via `layoutChunks40At`). -/
def extractValueCollision40At (mode : PackingMode) (hash : ByteArray → ByteArray) :
    Nat → Desc → Value → Value → Option (ByteArray × ByteArray)
  | 0, _, _, _ => none
  | budget + 1, shape, left, right =>
    match merkleLayout40 mode shape left, merkleLayout40 mode shape right with
    | .ok lL, .ok lR =>
      match layoutChunks40At mode hash budget lL, layoutChunks40At mode hash budget lR with
      | .ok cL, .ok cR =>
        let tL := layoutCompactTree40 lL cL
        let tR := layoutCompactTree40 lR cR
        let rL := tL.eval hash
        let rR := tR.eval hash
        let topCol : Option (ByteArray × ByteArray) :=
          match lL.mixin, lR.mixin with
          | some wL, some wR =>
            if combine40 hash rL wL != combine40 hash rR wR then none
            else if rL != rR || wL != wR then
              some (rL ++ wL, rR ++ wR)
            else findTreeCollision40 hash tL tR
          | none, none =>
            findTreeCollision40 hash tL tR
          | _, _ => none
        match topCol with
        | some col => some col
        | none =>
          match lL.leaves, lR.leaves with
          | .nested sL, .nested sR =>
            findNestedCollision40 (extractValueCollision40At mode hash budget) sL sR
          | _, _ => none
      | _, _ => none
    | _, _ => none

/-- Top-level constructive 80-byte collision extractor for SSZ-40 values. -/
def extractValueCollision40 (mode : PackingMode) (hash : ByteArray → ByteArray)
    (shape : Desc) (left right : Value) : Option (ByteArray × ByteArray) :=
  extractValueCollision40At mode hash shape.nesting shape left right

private theorem layoutChunks40At_widths {mode : PackingMode} {hash : ByteArray → ByteArray}
    (hw : Width40 hash) :
    ∀ (budget : Nat) {shape : Desc} {value : Value} {layout : MerkleLayout} {chunks : Array Bytes},
      merkleLayout40 mode shape value = .ok layout →
      layoutChunks40At mode hash budget layout = .ok chunks →
      ∀ c ∈ chunks, c.size = 40 := by
  intro budget
  induction budget with
  | zero =>
    intro shape value layout chunks hlay hch
    cases hlv : layout.leaves with
    | packed cs =>
      simp only [layoutChunks40At, hlv, Except.ok.injEq] at hch
      subst hch
      exact (merkleLayout40_widths hlay).1 cs hlv
    | nested slots =>
      let f : Option (Desc × Value) → Except Err Bytes := fun slot =>
        match slot with
        | none => .ok zeroNode40
        | some (sh, v) => hashTreeRoot40At mode hash 0 sh v
      simp only [layoutChunks40At, hlv] at hch
      change (match slots.mapM (m := Except Err) f with
        | Except.error e => Except.error e | Except.ok out => Except.ok out.toArray) = .ok chunks at hch
      cases hm : slots.mapM (m := Except Err) f with
      | error e => simp [hm] at hch
      | ok out =>
        simp only [hm, Except.ok.injEq] at hch; subst hch
        intro c hc
        have hc' : c ∈ out := by simpa using hc
        have hall : ∀ (ss : List (Option (Desc × Value))) (res : List Bytes),
            ss.mapM (m := Except Err) f = .ok res → ∀ x ∈ res, x.size = 40 := by
          intro ss; induction ss with
          | nil => intro res hr x hx; cases hr; cases hx
          | cons s rest ihs =>
            intro res hr x hx
            cases s with
            | none =>
              simp only [List.mapM_cons, f, Bind.bind, Except.bind, pure, Except.pure] at hr
              cases hrest : rest.mapM (m := Except Err) f with
              | error e => rw [hrest] at hr; cases hr
              | ok rs =>
                rw [hrest] at hr; simp only [Except.ok.injEq] at hr; subst hr
                rcases List.mem_cons.mp hx with rfl | hmem
                · exact zeroNode40_size
                · exact ihs rs hrest x hmem
            | some p =>
              simp [List.mapM_cons, f, hashTreeRoot40At, Bind.bind, Except.bind] at hr
        exact hall slots out hm c hc'
  | succ budget ih =>
    intro shape value layout chunks hlay hch
    cases hlv : layout.leaves with
    | packed cs =>
      simp only [layoutChunks40At, hlv, Except.ok.injEq] at hch
      subst hch
      exact (merkleLayout40_widths hlay).1 cs hlv
    | nested slots =>
      let f : Option (Desc × Value) → Except Err Bytes := fun slot =>
        match slot with
        | none => .ok zeroNode40
        | some (sh, v) => hashTreeRoot40At mode hash (budget + 1) sh v
      simp only [layoutChunks40At, hlv] at hch
      change (match slots.mapM (m := Except Err) f with
        | Except.error e => Except.error e | Except.ok out => Except.ok out.toArray) = .ok chunks at hch
      cases hm : slots.mapM (m := Except Err) f with
      | error e => simp [hm] at hch
      | ok out =>
        simp only [hm, Except.ok.injEq] at hch; subst hch
        intro c hc
        have hc' : c ∈ out := by simpa using hc
        have hroot_sz : ∀ sh v r, hashTreeRoot40At mode hash (budget + 1) sh v = .ok r → r.size = 40 := by
          intro sh v r hr
          unfold hashTreeRoot40At at hr
          cases hl' : merkleLayout40 mode sh v with
          | error e => simp [hl'] at hr
          | ok lay' =>
            simp only [hl'] at hr
            cases hc' : layoutChunks40At mode hash budget lay' with
            | error e => simp [hc'] at hr
            | ok cs' =>
              simp only [hc'] at hr
              have hcs'w := ih hl' hc'
              cases hmx' : lay'.mixin with
              | some w =>
                cases hlim' : lay'.limit with
                | none =>
                  simp only [hlim', hmx', Except.ok.injEq] at hr
                  rw [← hr]; exact combine40_size hw _ _
                | some cap =>
                  simp only [hlim', hmx'] at hr
                  cases hmb : merkleizeBounded40 hash cs' (some cap) with
                  | error e => simp [hmb] at hr
                  | ok tr =>
                    simp only [hmb, Except.ok.injEq] at hr
                    rw [← hr]; exact combine40_size hw _ _
              | none =>
                cases hlim' : lay'.limit with
                | none =>
                  simp only [hlim', hmx', Except.ok.injEq] at hr
                  rw [← hr, merkleizeProgressive40, ← buildProgressiveTree40_eval]
                  exact CompactTree40.eval_size hw
                    (buildProgressiveTree40_wellSized cs'.toList (fun x hx => hcs'w x (by simpa using hx)))
                | some cap =>
                  simp only [hlim', hmx', merkleizeBounded40] at hr
                  by_cases hcap : cap < cs'.size
                  · simp only [hcap, ↓reduceIte] at hr; cases hr
                  · simp only [hcap, ↓reduceIte, Except.ok.injEq] at hr
                    have hev := buildBoundedTree40_eval hash cs' (depthFor cap) 0
                    have hev' : (buildBoundedTree40 cs' (depthFor cap) 0).eval hash =
                        subtreeRoot (combine40 hash) (depthFor cap) (padded zeroNode40 cs') := by
                      rw [hev]; apply subtreeRoot_congr; intro i _; simp
                    rw [← hr, ← hev']
                    exact CompactTree40.eval_size hw (buildBoundedTree40_wellSized cs' hcs'w _ _)
        have hall : ∀ (ss : List (Option (Desc × Value))) (res : List Bytes),
            ss.mapM (m := Except Err) f = .ok res → ∀ x ∈ res, x.size = 40 := by
          intro ss; induction ss with
          | nil => intro res hr x hx; cases hr; cases hx
          | cons s rest ihs =>
            intro res hr x hx
            cases s with
            | none =>
              simp only [List.mapM_cons, f, Bind.bind, Except.bind, pure, Except.pure] at hr
              cases hrest : rest.mapM (m := Except Err) f with
              | error e => rw [hrest] at hr; cases hr
              | ok rs =>
                rw [hrest] at hr; simp only [Except.ok.injEq] at hr; subst hr
                rcases List.mem_cons.mp hx with rfl | hmem
                · exact zeroNode40_size
                · exact ihs rs hrest x hmem
            | some p =>
              obtain ⟨sh, v⟩ := p
              simp only [List.mapM_cons, f, Bind.bind, Except.bind, pure, Except.pure] at hr
              cases h1 : hashTreeRoot40At mode hash (budget + 1) sh v with
              | error e => simp [h1] at hr
              | ok r1 =>
                simp only [h1] at hr
                cases hrest : rest.mapM (m := Except Err) f with
                | error e => rw [hrest] at hr; cases hr
                | ok rs =>
                  rw [hrest] at hr; simp only [Except.ok.injEq] at hr; subst hr
                  rcases List.mem_cons.mp hx with rfl | hmem
                  · exact hroot_sz sh v x h1
                  · exact ihs rs hrest x hmem
        exact hall slots out hm c hc'

private theorem findNestedCollision40_sound
    {rec : Desc → Value → Value → Option (ByteArray × ByteArray)}
    {P : ByteArray × ByteArray → Prop}
    (hrec : ∀ sh v1 v2 col, rec sh v1 v2 = some col → P col) :
    ∀ sL sR col, findNestedCollision40 rec sL sR = some col → P col
  | [], _, _, h => by cases h
  | some (s1, v1) :: r1, some (_, v2) :: r2, col, h => by
    unfold findNestedCollision40 at h
    cases hc : rec s1 v1 v2 with
    | some c => simp only [hc] at h; cases h; exact hrec s1 v1 v2 col hc
    | none => simp only [hc] at h; exact findNestedCollision40_sound hrec r1 r2 col h
  | none :: r1, none :: r2, col, h =>
    findNestedCollision40_sound hrec r1 r2 col h
  | some _ :: _, [], _, h => by cases h
  | some _ :: _, none :: _, _, h => by cases h
  | none :: _, [], _, h => by cases h
  | none :: _, some _ :: _, _, h => by cases h

/-- **Soundness of `extractValueCollision40At`**: every pair it returns is a verified
80-byte collision in `hash`. -/
theorem extractValueCollision40At_sound (mode : PackingMode) (hash : ByteArray → ByteArray)
    (hw : Width40 hash) :
    ∀ (budget : Nat) (shape : Desc) (left right : Value) {a b : ByteArray},
      extractValueCollision40At mode hash budget shape left right = some (a, b) →
      Collision80 hash a b
  | 0, _, _, _, _, _, h => by cases h
  | budget + 1, shape, left, right, a, b, h => by
    unfold extractValueCollision40At at h
    cases hlL : merkleLayout40 mode shape left with
    | error e => simp [hlL] at h
    | ok lL =>
      cases hlR : merkleLayout40 mode shape right with
      | error e => simp [hlL, hlR] at h
      | ok lR =>
        simp only [hlL, hlR] at h
        cases hcL : layoutChunks40At mode hash budget lL with
        | error e => simp [hcL] at h
        | ok cL =>
          cases hcR : layoutChunks40At mode hash budget lR with
          | error e => simp [hcL, hcR] at h
          | ok cR =>
            simp only [hcL, hcR] at h
            have hcLw := layoutChunks40At_widths hw budget hlL hcL
            have hcRw := layoutChunks40At_widths hw budget hlR hcR
            have htLw := layoutCompactTree40_wellSized lL cL hcLw
            have htRw := layoutCompactTree40_wellSized lR cR hcRw
            let tL := layoutCompactTree40 lL cL
            let tR := layoutCompactTree40 lR cR
            change (match (match lL.mixin, lR.mixin with
              | some wL, some wR =>
                if combine40 hash (tL.eval hash) wL != combine40 hash (tR.eval hash) wR then none
                else if tL.eval hash != tR.eval hash || wL != wR then
                  some (tL.eval hash ++ wL, tR.eval hash ++ wR)
                else findTreeCollision40 hash tL tR
              | none, none => findTreeCollision40 hash tL tR
              | _, _ => none) with
              | some col => some col
              | none => match lL.leaves, lR.leaves with
                | .nested sL, .nested sR =>
                  findNestedCollision40 (extractValueCollision40At mode hash budget) sL sR
                | _, _ => none) = some (a, b) at h
            cases htop : (match lL.mixin, lR.mixin with
              | some wL, some wR =>
                if combine40 hash (tL.eval hash) wL != combine40 hash (tR.eval hash) wR then none
                else if tL.eval hash != tR.eval hash || wL != wR then
                  some (tL.eval hash ++ wL, tR.eval hash ++ wR)
                else findTreeCollision40 hash tL tR
              | none, none => findTreeCollision40 hash tL tR
              | _, _ => none) with
            | some col =>
              rw [htop] at h; cases h
              cases hmxL : lL.mixin with
              | none =>
                cases hmxR : lR.mixin with
                | none =>
                  simp only [hmxL, hmxR] at htop
                  exact findTreeCollision40_sound hw tL tR htLw htRw htop
                | some wR => simp [hmxL, hmxR] at htop
              | some wL =>
                cases hmxR : lR.mixin with
                | none => simp [hmxL, hmxR] at htop
                | some wR =>
                  simp only [hmxL, hmxR] at htop
                  split at htop
                  · cases htop
                  · rename_i heq
                    have heq' : combine40 hash (tL.eval hash) wL =
                        combine40 hash (tR.eval hash) wR := by simpa using heq
                    split at htop
                    · rename_i hdiff
                      cases htop
                      have hne : tL.eval hash ≠ tR.eval hash ∨ wL ≠ wR := by simpa using hdiff
                      exact pair_collision40 (CompactTree40.eval_size hw htLw)
                        ((merkleLayout40_widths hlL).2 wL hmxL)
                        (CompactTree40.eval_size hw htRw)
                        ((merkleLayout40_widths hlR).2 wR hmxR) heq' hne
                    · exact findTreeCollision40_sound hw tL tR htLw htRw htop
            | none =>
              rw [htop] at h
              cases hlvL : lL.leaves with
              | packed _ => simp [hlvL] at h
              | nested sL =>
                cases hlvR : lR.leaves with
                | packed _ => simp [hlvL, hlvR] at h
                | nested sR =>
                  simp only [hlvL, hlvR] at h
                  exact findNestedCollision40_sound
                    (fun sh v1 v2 col hc => extractValueCollision40At_sound mode hash hw budget sh v1 v2 hc)
                    sL sR (a, b) h

/-! ## Completeness: no extracted collision implies value equality -/

private inductive SlotsMatch : List (Option (Desc × Value)) → List (Option (Desc × Value)) → Prop
  | nil : SlotsMatch [] []
  | consNone {r1 r2} : SlotsMatch r1 r2 → SlotsMatch (none :: r1) (none :: r2)
  | consSome {d v1 v2 r1 r2} : SlotsMatch r1 r2 → SlotsMatch (some (d, v1) :: r1) (some (d, v2) :: r2)

private theorem slotsMatch_same_elem (elem : Desc) :
    ∀ (l1 l2 : List Value), l1.length = l2.length →
      SlotsMatch (l1.map fun v => some (elem, v)) (l2.map fun v => some (elem, v))
  | [], [], _ => .nil
  | _ :: xs, _ :: ys, h => .consSome (slotsMatch_same_elem elem xs ys (by simpa using h))

private theorem slotsMatch_zip :
    ∀ (fs : List Desc) (v1 v2 : List Value), fs.length = v1.length → fs.length = v2.length →
      SlotsMatch ((fs.zip v1).map some) ((fs.zip v2).map some)
  | [], [], [], _, _ => .nil
  | f :: fs, x :: v1, y :: v2, h1, h2 =>
    .consSome (slotsMatch_zip fs v1 v2 (by simpa using h1) (by simpa using h2))

private theorem slotsMatch_placeSlots :
    ∀ (act : List Bool) (fs : List Desc) (v1 v2 : List Value)
      (r1 r2 : List (Option (Desc × Value))),
      fs.length = v1.length → fs.length = v2.length →
      placeSlots act (fs.zip v1) = .ok r1 → placeSlots act (fs.zip v2) = .ok r2 →
      SlotsMatch r1 r2
  | [], [], [], [], r1, r2, _, _, hp1, hp2 => by
    cases hp1; cases hp2; exact .nil
  | [], _ :: _, [], _, _, _, h1, _, _, _ => by simp at h1
  | [], _ :: _, _ :: _, _, _, _, _, _, hp1, _ => by simp [placeSlots] at hp1
  | false :: act, fs, v1, v2, r1, r2, h1, h2, hp1, hp2 => by
    simp only [placeSlots, Bind.bind, Except.bind, pure, Except.pure] at hp1 hp2
    cases hr1 : placeSlots act (fs.zip v1) with
    | error e => simp [hr1] at hp1
    | ok t1 =>
      cases hr2 : placeSlots act (fs.zip v2) with
      | error e => simp [hr2] at hp2
      | ok t2 =>
        simp only [hr1, hr2, Except.ok.injEq] at hp1 hp2
        subst hp1; subst hp2
        exact .consNone (slotsMatch_placeSlots act fs v1 v2 t1 t2 h1 h2 hr1 hr2)
  | true :: act, [], _, _, _, _, _, _, hp1, _ => by simp [placeSlots] at hp1
  | true :: act, f :: fs, x :: v1, y :: v2, r1, r2, h1, h2, hp1, hp2 => by
    simp only [List.zip_cons_cons, placeSlots, Bind.bind, Except.bind, pure, Except.pure] at hp1 hp2
    cases hr1 : placeSlots act (fs.zip v1) with
    | error e => simp [hr1] at hp1
    | ok t1 =>
      cases hr2 : placeSlots act (fs.zip v2) with
      | error e => simp [hr2] at hp2
      | ok t2 =>
        simp only [hr1, hr2, Except.ok.injEq] at hp1 hp2
        subst hp1; subst hp2
        exact .consSome (slotsMatch_placeSlots act fs v1 v2 t1 t2 (by simpa using h1)
          (by simpa using h2) hr1 hr2)
  | true :: _, _ :: _, [], _, _, _, h1, _, _, _ => by simp at h1
  | true :: _, _ :: _, _ :: _, [], _, _, _, h2, _, _ => by simp at h2

private def Leaves.isNested : Leaves → Bool
  | .packed _ => false
  | .nested _ => true

/-- Two values of the same well-formed type always share the same layout kind (packed vs nested,
mixin presence) and, once mixins agree, share the same `limit` and `leaves.count`. -/
private theorem merkleLayout40_same_shape_info {mode : PackingMode} {shape : Desc}
    {left right : Value} {lL lR : MerkleLayout}
    (sound : shape.wellFormed = .ok ())
    (leftFits : Fits shape left) (rightFits : Fits shape right)
    (leftSized : CommitmentSized shape left) (rightSized : CommitmentSized shape right)
    (hL : merkleLayout40 mode shape left = .ok lL)
    (hR : merkleLayout40 mode shape right = .ok lR) :
    (lL.leaves.isNested = lR.leaves.isNested) ∧
    (lL.mixin.isSome = lR.mixin.isSome) ∧
    (lL.mixin = lR.mixin → lL.limit = lR.limit ∧ lL.leaves.count = lR.leaves.count) := by
  cases shape with
  | bool =>
    cases leftFits; cases rightFits
    simp only [merkleLayout40, fixedLeaf40, serialize, MerkleLayout.packing, Except.ok.injEq] at hL hR
    subst hL; subst hR
    exact ⟨rfl, rfl, fun _ => by simp [Leaves.count, packBytes40_size]⟩
  | uint w =>
    cases leftFits with | @uint _ nL hL' =>
    cases rightFits with | @uint _ nR hR' =>
    unfold merkleLayout40 fixedLeaf40 at hL hR
    cases h1 : serialize (.uint w) (.uint nL) with
    | error e => simp [h1] at hL
    | ok b1 =>
      cases h2 : serialize (.uint w) (.uint nR) with
      | error e => simp [h2] at hR
      | ok b2 =>
        simp only [h1, h2, MerkleLayout.packing, Except.ok.injEq] at hL hR
        subst hL; subst hR
        have hsz1 := serialize_size_of_wellFormed sound (Fits.uint hL') rfl h1
        have hsz2 := serialize_size_of_wellFormed sound (Fits.uint hR') rfl h2
        exact ⟨rfl, rfl, fun _ => by simp only [Leaves.count, packBytes40_size, hsz1, hsz2, and_self]⟩
  | byteVector len =>
    cases leftFits with | byteVector hl =>
    cases rightFits with | byteVector hr =>
    simp only [merkleLayout40, hl, hr, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
      MerkleLayout.packing, Except.ok.injEq] at hL hR
    subst hL; subst hR
    exact ⟨rfl, rfl, fun _ => by simp [Leaves.count, packBytes40_size, hl, hr]⟩
  | byteList lim =>
    cases leftFits with | @byteList _ dL hl =>
    cases rightFits with | @byteList _ dR hr =>
    cases leftSized with | byteList hsl =>
    cases rightSized with | byteList hsr =>
    have hnl : ¬ (dL.size > lim) := by omega
    have hnr : ¬ (dR.size > lim) := by omega
    simp only [merkleLayout40, hnl, hnr, ↓reduceIte, MerkleLayout.packing,
      Except.ok.injEq] at hL hR
    subst hL; subst hR
    refine ⟨rfl, by simp only [Option.isSome], fun hmx => ?_⟩
    have hlen := lengthWord40_injective hsl hsr (Option.some.inj hmx)
    simp only [Leaves.count, packBytes40_size, hlen, and_self]
  | bitVector len =>
    cases leftFits with | bitVector hl =>
    cases rightFits with | bitVector hr =>
    simp only [merkleLayout40, hl, hr, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
      MerkleLayout.packing, Except.ok.injEq] at hL hR
    subst hL; subst hR
    exact ⟨rfl, rfl, fun _ => by simp [Leaves.count, packedBits40_size, hl, hr]⟩
  | bitList lim =>
    cases leftFits with | @bitList _ dL hl =>
    cases rightFits with | @bitList _ dR hr =>
    cases leftSized with | bitList hsl =>
    cases rightSized with | bitList hsr =>
    have hnl : ¬ (dL.size > lim) := by omega
    have hnr : ¬ (dR.size > lim) := by omega
    simp only [merkleLayout40, hnl, hnr, ↓reduceIte, MerkleLayout.packing,
      Except.ok.injEq] at hL hR
    subst hL; subst hR
    refine ⟨rfl, by simp only [Option.isSome], fun hmx => ?_⟩
    have hlen := lengthWord40_injective hsl hsr (Option.some.inj hmx)
    simp only [Leaves.count, packedBits40_size, hlen, and_self]
  | progressiveBitList lim =>
    cases leftFits with | progressiveBitList hl =>
    cases rightFits with | progressiveBitList hr =>
    cases leftSized with | progressiveBitList hsl =>
    cases rightSized with | progressiveBitList hsr =>
    simp only [merkleLayout40, boundCheck_of_withinBound _ _ hl, boundCheck_of_withinBound _ _ hr,
      MerkleLayout.packing, Except.ok.injEq] at hL hR
    subst hL; subst hR
    refine ⟨rfl, by simp only [Option.isSome], fun hmx => ?_⟩
    have hlen := lengthWord40_injective hsl hsr (Option.some.inj hmx)
    simp only [Leaves.count, packedBits40_size, hlen, and_self]
  | vector elem len =>
    cases leftFits with | @vector _ _ eL hl heL =>
    cases rightFits with | @vector _ _ eR hr heR =>
    have hnl : (eL.length != len) = false := by simp [hl]
    have hnr : (eR.length != len) = false := by simp [hr]
    simp only [merkleLayout40, hnl, hnr, Bool.false_eq_true, ↓reduceIte, sequenceLayout40] at hL hR
    by_cases hbas : elem.isBasic = true
    · simp only [hbas, ↓reduceIte] at hL hR
      obtain ⟨p1, hp1, hsz1⟩ := serializeEach_basic_size hbas _ heL
      obtain ⟨p2, hp2, hsz2⟩ := serializeEach_basic_size hbas _ heR
      simp only [hp1, hp2, MerkleLayout.packing, Except.ok.injEq] at hL hR
      subst hL; subst hR
      exact ⟨rfl, rfl, fun _ => by simp [Leaves.count, packElements40, packBytes40_size, hsz1, hsz2, hl, hr]⟩
    · simp only [Bool.eq_false_iff.mpr hbas, Bool.false_eq_true, ↓reduceIte, MerkleLayout.nesting,
        Except.ok.injEq] at hL hR
      subst hL; subst hR
      exact ⟨rfl, rfl, fun _ => by simp only [Leaves.count, List.length_map, hl, hr, and_self]⟩
  | list elem lim =>
    cases leftFits with | @list _ _ eL hl heL =>
    cases rightFits with | @list _ _ eR hr heR =>
    cases leftSized with | list hsl _ =>
    cases rightSized with | list hsr _ =>
    have hnl : ¬ (eL.length > lim) := by omega
    have hnr : ¬ (eR.length > lim) := by omega
    simp only [merkleLayout40, hnl, hnr, ↓reduceIte, sequenceLayout40] at hL hR
    by_cases hbas : elem.isBasic = true
    · simp only [hbas, ↓reduceIte] at hL hR
      obtain ⟨p1, hp1, hsz1⟩ := serializeEach_basic_size hbas _ heL
      obtain ⟨p2, hp2, hsz2⟩ := serializeEach_basic_size hbas _ heR
      simp only [hp1, hp2, MerkleLayout.packing, Except.ok.injEq] at hL hR
      subst hL; subst hR
      refine ⟨rfl, by simp only [Option.isSome], fun hmx => ?_⟩
      have hlen := lengthWord40_injective hsl hsr (Option.some.inj hmx)
      simp only [Leaves.count, packElements40, packBytes40_size, hsz1, hsz2, hlen, and_self]
    · simp only [Bool.eq_false_iff.mpr hbas, Bool.false_eq_true, ↓reduceIte, MerkleLayout.nesting,
        Except.ok.injEq] at hL hR
      subst hL; subst hR
      refine ⟨rfl, by simp only [Option.isSome], fun hmx => ?_⟩
      have hlen := lengthWord40_injective hsl hsr (Option.some.inj hmx)
      simp only [Leaves.count, List.length_map, hlen, and_self]
  | progressiveList elem lim =>
    cases leftFits with | progressiveList hl heL =>
    cases rightFits with | progressiveList hr heR =>
    cases leftSized with | progressiveList hsl _ =>
    cases rightSized with | progressiveList hsr _ =>
    simp only [merkleLayout40, boundCheck_of_withinBound _ _ hl, boundCheck_of_withinBound _ _ hr,
      sequenceLayout40] at hL hR
    by_cases hbas : elem.isBasic = true
    · simp only [hbas, ↓reduceIte] at hL hR
      obtain ⟨p1, hp1, hsz1⟩ := serializeEach_basic_size hbas _ heL
      obtain ⟨p2, hp2, hsz2⟩ := serializeEach_basic_size hbas _ heR
      simp only [hp1, hp2, MerkleLayout.packing, Except.ok.injEq] at hL hR
      subst hL; subst hR
      refine ⟨rfl, by simp only [Option.isSome], fun hmx => ?_⟩
      have hlen := lengthWord40_injective hsl hsr (Option.some.inj hmx)
      simp only [Leaves.count, packElements40, packBytes40_size, hsz1, hsz2, hlen, and_self]
    · simp only [Bool.eq_false_iff.mpr hbas, Bool.false_eq_true, ↓reduceIte, MerkleLayout.nesting,
        Except.ok.injEq] at hL hR
      subst hL; subst hR
      refine ⟨rfl, by simp only [Option.isSome], fun hmx => ?_⟩
      have hlen := lengthWord40_injective hsl hsr (Option.some.inj hmx)
      simp only [Leaves.count, List.length_map, hlen, and_self]
  | container names fields =>
    cases leftFits with | @container _ _ vL hl _ =>
    cases rightFits with | @container _ _ vR hr _ =>
    have hnl : (fields.length != vL.length) = false := by simp [hl]
    have hnr : (fields.length != vR.length) = false := by simp [hr]
    simp only [merkleLayout40, hnl, hnr, Bool.false_eq_true, ↓reduceIte,
      MerkleLayout.nesting, Except.ok.injEq] at hL hR
    subst hL; subst hR
    exact ⟨rfl, rfl, fun _ => ⟨rfl, by simp only [Leaves.count, List.length_map, List.length_zip]; omega⟩⟩
  | progressiveContainer active names fields =>
    cases leftFits with | @progressiveContainer _ _ _ vL hl _ =>
    cases rightFits with | @progressiveContainer _ _ _ vR hr _ =>
    simp only [merkleLayout40] at hL hR
    cases h1 : layoutSlots active fields vL with
    | error e => rw [h1] at hL; cases hL
    | ok s1 =>
      cases h2 : layoutSlots active fields vR with
      | error e => rw [h2] at hR; cases hR
      | ok s2 =>
        rw [h1] at hL; rw [h2] at hR
        simp only [MerkleLayout.nesting, Except.ok.injEq] at hL hR
        subst hL; subst hR
        have hlen1 : s1.length = active.length := by
          unfold layoutSlots at h1
          simp only [Bind.bind, Except.bind] at h1
          split at h1; · cases h1
          split at h1; · cases h1
          exact placeSlots_len _ _ _ h1
        have hlen2 : s2.length = active.length := by
          unfold layoutSlots at h2
          simp only [Bind.bind, Except.bind] at h2
          split at h2; · cases h2
          split at h2; · cases h2
          exact placeSlots_len _ _ _ h2
        exact ⟨rfl, rfl, fun _ => by simp [Leaves.count, hlen1, hlen2]⟩
  | compatibleUnion selectors options =>
    cases leftFits with | compatibleUnion hbL hnL _ =>
    cases rightFits with | compatibleUnion hbR hnR _ =>
    simp only [merkleLayout40, hnL, hnR, selectorWord40, checkSelector_of_range hbL,
      checkSelector_of_range hbR, MerkleLayout.nesting, Except.ok.injEq] at hL hR
    subst hL; subst hR
    exact ⟨rfl, by simp only [Option.isSome], fun _ => ⟨rfl, rfl⟩⟩

private theorem nested_slots_shapes_match {mode : PackingMode} {shape : Desc}
    {left right : Value} {sL sR : List (Option (Desc × Value))} {lim : Option Nat} {mx : Option Bytes}
    (sound : shape.wellFormed = .ok ())
    (leftFits : Fits shape left) (rightFits : Fits shape right)
    (leftSized : CommitmentSized shape left) (rightSized : CommitmentSized shape right)
    (hL : merkleLayout40 mode shape left = .ok ⟨.nested sL, lim, mx⟩)
    (hR : merkleLayout40 mode shape right = .ok ⟨.nested sR, lim, mx⟩) :
    SlotsMatch sL sR := by
  have hlen : sL.length = sR.length :=
    ((merkleLayout40_same_shape_info sound leftFits rightFits leftSized rightSized hL hR).2.2 rfl).2
  cases shape with
  | bool =>
    cases leftFits
    simp [merkleLayout40, fixedLeaf40, serialize, MerkleLayout.packing] at hL
  | uint w =>
    cases leftFits with | @uint _ nL _ =>
    unfold merkleLayout40 fixedLeaf40 at hL
    cases hs : serialize (.uint w) (.uint nL) <;> simp [hs, MerkleLayout.packing] at hL
  | byteVector len =>
    cases leftFits with | byteVector hl =>
    simp [merkleLayout40, hl, MerkleLayout.packing] at hL
  | byteList lim' =>
    cases leftFits with | @byteList _ dL hl =>
    have hnl : ¬ (dL.size > lim') := by omega
    simp [merkleLayout40, hnl, MerkleLayout.packing] at hL
  | bitVector len =>
    cases leftFits with | bitVector hl =>
    simp [merkleLayout40, hl, MerkleLayout.packing] at hL
  | bitList lim' =>
    cases leftFits with | @bitList _ dL hl =>
    have hnl : ¬ (dL.size > lim') := by omega
    simp [merkleLayout40, hnl, MerkleLayout.packing] at hL
  | progressiveBitList lim' =>
    cases leftFits with | progressiveBitList hl =>
    simp [merkleLayout40, boundCheck_of_withinBound _ _ hl, MerkleLayout.packing] at hL
  | vector elem len =>
    cases leftFits with | @vector _ _ eL hl _ =>
    cases rightFits with | @vector _ _ eR hr _ =>
    simp only [merkleLayout40, hl, hr, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
      sequenceLayout40] at hL hR
    by_cases hbas : elem.isBasic = true
    · simp only [hbas, ↓reduceIte] at hL
      cases hse : serializeEach elem eL <;> simp [hse, MerkleLayout.packing] at hL
    · simp only [Bool.eq_false_iff.mpr hbas, Bool.false_eq_true, ↓reduceIte, MerkleLayout.nesting, Except.ok.injEq,
        MerkleLayout.mk.injEq, Leaves.nested.injEq] at hL hR
      have hsL := hL.1; have hsR := hR.1; subst hsL; subst hsR
      exact slotsMatch_same_elem elem eL eR (hl.trans hr.symm)
  | list elem lim' =>
    cases leftFits with | @list _ _ eL hl _ =>
    cases rightFits with | @list _ _ eR hr _ =>
    have hnl : ¬ (eL.length > lim') := by omega
    have hnr : ¬ (eR.length > lim') := by omega
    simp only [merkleLayout40, hnl, hnr, ↓reduceIte, sequenceLayout40] at hL hR
    by_cases hbas : elem.isBasic = true
    · simp only [hbas, ↓reduceIte] at hL
      cases hse : serializeEach elem eL <;> simp [hse, MerkleLayout.packing] at hL
    · simp only [Bool.eq_false_iff.mpr hbas, Bool.false_eq_true, ↓reduceIte, MerkleLayout.nesting, Except.ok.injEq,
        MerkleLayout.mk.injEq, Leaves.nested.injEq] at hL hR
      have hsL := hL.1; have hsR := hR.1; subst hsL; subst hsR
      exact slotsMatch_same_elem elem eL eR (by simpa using hlen)
  | progressiveList elem lim' =>
    cases leftFits with | @progressiveList _ _ eL hl _ =>
    cases rightFits with | @progressiveList _ _ eR hr _ =>
    simp only [merkleLayout40, boundCheck_of_withinBound _ _ hl, boundCheck_of_withinBound _ _ hr,
      sequenceLayout40] at hL hR
    by_cases hbas : elem.isBasic = true
    · simp only [hbas, ↓reduceIte] at hL
      cases hse : serializeEach elem eL <;> simp [hse, MerkleLayout.packing] at hL
    · simp only [Bool.eq_false_iff.mpr hbas, Bool.false_eq_true, ↓reduceIte, MerkleLayout.nesting, Except.ok.injEq,
        MerkleLayout.mk.injEq, Leaves.nested.injEq] at hL hR
      have hsL := hL.1; have hsR := hR.1; subst hsL; subst hsR
      exact slotsMatch_same_elem elem eL eR (by simpa using hlen)
  | container names fields =>
    cases leftFits with | @container _ _ vL hl _ =>
    cases rightFits with | @container _ _ vR hr _ =>
    have hnl : (fields.length != vL.length) = false := by simp [hl]
    have hnr : (fields.length != vR.length) = false := by simp [hr]
    simp only [merkleLayout40, hnl, hnr, Bool.false_eq_true, ↓reduceIte,
      MerkleLayout.nesting, Except.ok.injEq, MerkleLayout.mk.injEq, Leaves.nested.injEq] at hL hR
    obtain ⟨rfl, _, _⟩ := hL; obtain ⟨rfl, _, _⟩ := hR
    exact slotsMatch_zip fields _ _ hl hr
  | progressiveContainer active names fields =>
    cases leftFits with | @progressiveContainer _ _ _ vL hl _ =>
    cases rightFits with | @progressiveContainer _ _ _ vR hr _ =>
    simp only [merkleLayout40] at hL hR
    cases h1 : layoutSlots active fields vL with
    | error e => rw [h1] at hL; cases hL
    | ok a1 =>
      cases h2 : layoutSlots active fields vR with
      | error e => rw [h2] at hR; cases hR
      | ok a2 =>
        rw [h1] at hL; rw [h2] at hR
        simp only [MerkleLayout.nesting, Except.ok.injEq, MerkleLayout.mk.injEq,
          Leaves.nested.injEq] at hL hR
        obtain ⟨rfl, _, _⟩ := hL; obtain ⟨rfl, _, _⟩ := hR
        unfold layoutSlots at h1 h2
        simp only [hl, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,] at h1 h2

        split at h1; · cases h1
        split at h2; · cases h2
        exact slotsMatch_placeSlots active fields vL vR a1 a2 hl hr h1 h2
  | compatibleUnion selectors options =>
    cases leftFits with | @compatibleUnion _ _ selL optL valL hbL hnL _ =>
    cases rightFits with | @compatibleUnion _ _ selR optR valR hbR hnR _ =>
    have htop : maxSelector = 127 := rfl
    simp only [merkleLayout40, hnL, hnR, selectorWord40, checkSelector_of_range hbL,
      checkSelector_of_range hbR, MerkleLayout.nesting, Except.ok.injEq,
      MerkleLayout.mk.injEq] at hL hR
    obtain ⟨hsL, _, hmxL⟩ := hL; obtain ⟨hsR, _, hmxR⟩ := hR
    cases hsL; cases hsR
    have hsel := lengthWord40_injective (by omega : selL < 2 ^ 256) (by omega : selR < 2 ^ 256)
      (Option.some.inj (hmxL.trans hmxR.symm))
    subst hsel
    rw [hnL] at hnR
    have hopt := Except.ok.inj hnR
    subst hopt
    exact .consSome .nil

private theorem layoutChunks40At_eq_of_nested_none {mode : PackingMode}
    {hash : ByteArray → ByteArray} {budget : Nat}
    (ih : ∀ sh v1 v2 r, sh.nesting ≤ budget → sh.wellFormed = .ok () →
      Fits sh v1 → Fits sh v2 → CommitmentSized sh v1 → CommitmentSized sh v2 →
      hashTreeRoot40At mode hash budget sh v1 = .ok r →
      hashTreeRoot40At mode hash budget sh v2 = .ok r →
      extractValueCollision40At mode hash budget sh v1 v2 = none → v1 = v2) :
    ∀ (sL sR : List (Option (Desc × Value))) (cL cR : List Bytes),
      SlotsMatch sL sR →
      (∀ sh v, some (sh, v) ∈ sL → sh.nesting ≤ budget ∧ sh.wellFormed = .ok () ∧
        Fits sh v ∧ CommitmentSized sh v) →
      (∀ sh v, some (sh, v) ∈ sR → sh.nesting ≤ budget ∧ sh.wellFormed = .ok () ∧
        Fits sh v ∧ CommitmentSized sh v) →
      sL.mapM (m := Except Err) (fun slot => match slot with
        | none => Except.ok zeroNode40
        | some (sh, v) => hashTreeRoot40At mode hash budget sh v) = .ok cL →
      sR.mapM (m := Except Err) (fun slot => match slot with
        | none => Except.ok zeroNode40
        | some (sh, v) => hashTreeRoot40At mode hash budget sh v) = .ok cR →
      cL = cR →
      findNestedCollision40 (extractValueCollision40At mode hash budget) sL sR = none →
      sL = sR
  | [], [], _, _, .nil, _, _, _, _, _, _ => rfl
  | none :: r1, none :: r2, cL, cR, .consNone hrest, hLmem, hRmem, hm1, hm2, hceq, hfn => by
    let f : Option (Desc × Value) → Except Err Bytes := fun slot =>
      match slot with | none => Except.ok zeroNode40 | some (sh, v) => hashTreeRoot40At mode hash budget sh v
    change (none :: r1).mapM (m := Except Err) f = .ok cL at hm1
    change (none :: r2).mapM (m := Except Err) f = .ok cR at hm2
    simp only [List.mapM_cons, f, Bind.bind, Except.bind, pure, Except.pure] at hm1 hm2
    cases h1 : r1.mapM (m := Except Err) f with
    | error e => rw [h1] at hm1; cases hm1
    | ok t1 =>
      cases h2 : r2.mapM (m := Except Err) f with
      | error e => rw [h2] at hm2; cases hm2
      | ok t2 =>
        rw [h1] at hm1; rw [h2] at hm2
        simp only [Except.ok.injEq] at hm1 hm2
        subst hm1; subst hm2
        have ht : t1 = t2 := (List.cons.inj hceq).2
        congr 1
        exact layoutChunks40At_eq_of_nested_none ih r1 r2 t1 t2 hrest
          (fun sh v h => hLmem sh v (List.mem_cons_of_mem _ h))
          (fun sh v h => hRmem sh v (List.mem_cons_of_mem _ h)) h1 h2 ht hfn
  | some (d, v1) :: r1, some (_, v2) :: r2, cL, cR, .consSome hrest, hLmem, hRmem, hm1, hm2, hceq, hfn => by
    let f : Option (Desc × Value) → Except Err Bytes := fun slot =>
      match slot with | none => Except.ok zeroNode40 | some (sh, v) => hashTreeRoot40At mode hash budget sh v
    change (some (d, v1) :: r1).mapM (m := Except Err) f = .ok cL at hm1
    change (some (d, v2) :: r2).mapM (m := Except Err) f = .ok cR at hm2
    simp only [List.mapM_cons, f, Bind.bind, Except.bind, pure, Except.pure] at hm1 hm2
    cases hr1 : hashTreeRoot40At mode hash budget d v1 with
    | error e => simp [hr1] at hm1
    | ok root1 =>
      cases hr2 : hashTreeRoot40At mode hash budget d v2 with
      | error e => simp [hr2] at hm2
      | ok root2 =>
        simp only [hr1, hr2] at hm1 hm2
        cases h1 : r1.mapM (m := Except Err) f with
        | error e => rw [h1] at hm1; cases hm1
        | ok t1 =>
          cases h2 : r2.mapM (m := Except Err) f with
          | error e => rw [h2] at hm2; cases hm2
          | ok t2 =>
            rw [h1] at hm1; rw [h2] at hm2
            simp only [Except.ok.injEq] at hm1 hm2
            subst hm1; subst hm2
            obtain ⟨hrootEq, htEq⟩ := List.cons.inj hceq
            subst hrootEq
            unfold findNestedCollision40 at hfn
            cases hcol : extractValueCollision40At mode hash budget d v1 v2 with
            | some _ => simp [hcol] at hfn
            | none =>
              simp only [hcol] at hfn
              have ⟨hn1, hw1, hf1, hs1⟩ := hLmem d v1 List.mem_cons_self
              have ⟨_, _, hf2, hs2⟩ := hRmem d v2 List.mem_cons_self
              have hv : v1 = v2 := ih d v1 v2 root1 hn1 hw1 hf1 hf2 hs1 hs2 hr1 hr2 hcol
              subst hv
              congr 1
              exact layoutChunks40At_eq_of_nested_none ih r1 r2 t1 t2 hrest
                (fun sh v h => hLmem sh v (List.mem_cons_of_mem _ h))
                (fun sh v h => hRmem sh v (List.mem_cons_of_mem _ h)) h1 h2 htEq hfn

/-- Completeness of `extractValueCollision40At`: if two values have equal 40-byte roots and
the extractor returns `none`, then the two values are equal. -/
theorem extractValueCollision40At_none_eq (mode : PackingMode) (hash : ByteArray → ByteArray) :
    ∀ (budget : Nat) {shape : Desc} {left right : Value} {root : Bytes},
      shape.nesting ≤ budget → shape.wellFormed = .ok () →
      Fits shape left → Fits shape right →
      CommitmentSized shape left → CommitmentSized shape right →
      hashTreeRoot40At mode hash budget shape left = .ok root →
      hashTreeRoot40At mode hash budget shape right = .ok root →
      extractValueCollision40At mode hash budget shape left right = none →
      left = right
  | 0, shape, _, _, _, hbud, _, _, _, _, _, _, _, _ => by
    have := Desc.nesting_pos shape
    omega
  | budget + 1, shape, left, right, root, hbud, sound, leftFits, rightFits, leftSized, rightSized,
      hrootL, hrootR, hnone => by
    unfold hashTreeRoot40At at hrootL hrootR
    cases hlL : merkleLayout40 mode shape left with
    | error e => simp [hlL] at hrootL
    | ok lL =>
      cases hlR : merkleLayout40 mode shape right with
      | error e => simp [hlR] at hrootR
      | ok lR =>
        simp only [hlL, hlR] at hrootL hrootR
        cases hcL : layoutChunks40At mode hash budget lL with
        | error e => simp [hcL] at hrootL
        | ok cL =>
          cases hcR : layoutChunks40At mode hash budget lR with
          | error e => simp [hcR] at hrootR
          | ok cR =>
            simp only [hcL, hcR] at hrootL hrootR
            have htreeEval : ∀ (lay : MerkleLayout) (cs : Array Bytes) (tr : Bytes),
                (match lay.limit with
                  | none => Except.ok (merkleizeProgressive40 hash cs.toList)
                  | some cap => merkleizeBounded40 hash cs (some cap)) = .ok tr →
                (layoutCompactTree40 lay cs).eval hash = tr ∧
                (∀ cap, lay.limit = some cap → cs.size ≤ cap) := by
              intro lay cs tr htr
              cases hlim : lay.limit with
              | none =>
                simp only [hlim, Except.ok.injEq] at htr
                refine ⟨?_, fun _ h => by cases h⟩
                rw [← htr, layoutCompactTree40, hlim, buildProgressiveTree40_eval]; rfl
              | some cap =>
                simp only [hlim, merkleizeBounded40] at htr
                split at htr
                · cases htr
                · rename_i hle
                  simp only [Except.ok.injEq] at htr
                  refine ⟨?_, fun _ h => by cases h; omega⟩
                  rw [← htr, layoutCompactTree40, hlim, buildBoundedTree40_eval]
                  apply subtreeRoot_congr
                  intro i _; simp
            change (match (match lL.limit with
                | none => Except.ok (merkleizeProgressive40 hash cL.toList)
                | some cap => merkleizeBounded40 hash cL (some cap)) with
              | Except.error e => Except.error e
              | Except.ok tr => match lL.mixin with
                | none => Except.ok tr | some word => Except.ok (mixIn40 hash tr word)) = .ok root at hrootL
            change (match (match lR.limit with
                | none => Except.ok (merkleizeProgressive40 hash cR.toList)
                | some cap => merkleizeBounded40 hash cR (some cap)) with
              | Except.error e => Except.error e
              | Except.ok tr => match lR.mixin with
                | none => Except.ok tr | some word => Except.ok (mixIn40 hash tr word)) = .ok root at hrootR
            cases htrL : (match lL.limit with
                | none => Except.ok (merkleizeProgressive40 hash cL.toList)
                | some cap => merkleizeBounded40 hash cL (some cap)) with
            | error e => rw [htrL] at hrootL; cases hrootL
            | ok trL =>
              cases htrR : (match lR.limit with
                  | none => Except.ok (merkleizeProgressive40 hash cR.toList)
                  | some cap => merkleizeBounded40 hash cR (some cap)) with
              | error e => rw [htrR] at hrootR; cases hrootR
              | ok trR =>
                rw [htrL] at hrootL; rw [htrR] at hrootR
                obtain ⟨hevL, hcapL⟩ := htreeEval lL cL trL htrL
                obtain ⟨hevR, hcapR⟩ := htreeEval lR cR trR htrR
                have ⟨hkindSame, hmxSameKind, hshapeInfo⟩ :=
                  merkleLayout40_same_shape_info sound leftFits rightFits leftSized rightSized hlL hlR
                unfold extractValueCollision40At at hnone
                simp only [hlL, hlR, hcL, hcR] at hnone
                have htopRes : trL = trR ∧ lL.mixin = lR.mixin ∧
                    findTreeCollision40 hash (layoutCompactTree40 lL cL) (layoutCompactTree40 lR cR) = none ∧
                    (match lL.leaves, lR.leaves with
                      | .nested sL, .nested sR =>
                        findNestedCollision40 (extractValueCollision40At mode hash budget) sL sR = none
                      | _, _ => True) := by
                  cases hmxL : lL.mixin with
                  | none =>
                    cases hmxR : lR.mixin with
                    | some wR => simp [hmxL, hmxR] at hmxSameKind
                    | none =>
                      simp only [hmxL, hmxR, Except.ok.injEq] at hrootL hrootR hnone
                      subst hrootL
                      cases hftc : findTreeCollision40 hash (layoutCompactTree40 lL cL)
                          (layoutCompactTree40 lR cR) with
                      | some _ => rw [hftc] at hnone; cases hnone
                      | none =>
                        rw [hftc] at hnone
                        refine ⟨hrootR.symm, rfl, rfl, ?_⟩
                        cases hlv1 : lL.leaves <;> cases hlv2 : lR.leaves
                        · trivial
                        · trivial
                        · trivial
                        · rw [hlv1, hlv2] at hnone; exact hnone
                  | some wL =>
                    cases hmxR : lR.mixin with
                    | none => simp [hmxL, hmxR] at hmxSameKind
                    | some wR =>
                      simp only [hmxL, hmxR, mixIn40, Except.ok.injEq] at hrootL hrootR hnone
                      have hcombEq : combine40 hash trL wL = combine40 hash trR wR :=
                        hrootL.trans hrootR.symm
                      rw [hevL, hevR] at hnone
                      have hnotne : (combine40 hash trL wL != combine40 hash trR wR) = false := by
                        simp [hcombEq]
                      simp only [hnotne, Bool.false_eq_true, ↓reduceIte] at hnone
                      by_cases hdiff : (trL != trR || wL != wR) = true
                      · simp only [hdiff, ↓reduceIte] at hnone; cases hnone
                      · have hdiffF : (trL != trR || wL != wR) = false := Bool.eq_false_iff.mpr hdiff
                        simp only [hdiffF, Bool.false_eq_true, ↓reduceIte] at hnone
                        have ⟨htrEq, hwEq⟩ : trL = trR ∧ wL = wR := by
                          simpa [Bool.or_eq_true, bne_iff_ne, not_or, Decidable.not_not] using hdiff
                        cases hftc : findTreeCollision40 hash (layoutCompactTree40 lL cL)
                            (layoutCompactTree40 lR cR) with
                        | some _ => rw [hftc] at hnone; cases hnone
                        | none =>
                          rw [hftc] at hnone
                          refine ⟨htrEq, congrArg some hwEq, rfl, ?_⟩
                          cases hlv1 : lL.leaves <;> cases hlv2 : lR.leaves
                          · trivial
                          · trivial
                          · trivial
                          · rw [hlv1, hlv2] at hnone; exact hnone
                obtain ⟨htrEq, hmxEq, hftcNone, hnestNone⟩ := htopRes
                obtain ⟨hlimEq, hcntEq⟩ := hshapeInfo hmxEq
                have hcsLenL : cL.size = lL.leaves.count := by
                  cases hlv : lL.leaves with
                  | packed cs =>
                    simp only [layoutChunks40At, hlv, Except.ok.injEq] at hcL
                    subst hcL; rfl
                  | nested slots =>
                    let f : Option (Desc × Value) → Except Err Bytes := fun slot =>
                      match slot with | none => Except.ok zeroNode40 | some (sh, v) => hashTreeRoot40At mode hash budget sh v
                    simp only [layoutChunks40At, hlv] at hcL
                    change (match slots.mapM (m := Except Err) f with
                      | Except.error e => Except.error e | Except.ok out => Except.ok out.toArray) = .ok cL at hcL
                    cases hm : slots.mapM (m := Except Err) f with
                    | error e => simp [hm] at hcL
                    | ok out =>
                      simp only [hm, Except.ok.injEq] at hcL; subst hcL
                      have := mapM_except_length slots out hm
                      simp [Leaves.count, this]
                have hcsLenR : cR.size = lR.leaves.count := by
                  cases hlv : lR.leaves with
                  | packed cs =>
                    simp only [layoutChunks40At, hlv, Except.ok.injEq] at hcR
                    subst hcR; rfl
                  | nested slots =>
                    let f : Option (Desc × Value) → Except Err Bytes := fun slot =>
                      match slot with | none => Except.ok zeroNode40 | some (sh, v) => hashTreeRoot40At mode hash budget sh v
                    simp only [layoutChunks40At, hlv] at hcR
                    change (match slots.mapM (m := Except Err) f with
                      | Except.error e => Except.error e | Except.ok out => Except.ok out.toArray) = .ok cR at hcR
                    cases hm : slots.mapM (m := Except Err) f with
                    | error e => simp [hm] at hcR
                    | ok out =>
                      simp only [hm, Except.ok.injEq] at hcR; subst hcR
                      have := mapM_except_length slots out hm
                      simp [Leaves.count, this]
                have hcsLen : cL.size = cR.size := hcsLenL.trans (hcntEq.trans hcsLenR.symm)
                have hcEq : cL = cR := by
                  cases hlim : lL.limit with
                  | none =>
                    have hlimR : lR.limit = none := hlimEq.symm.trans hlim
                    simp only [layoutCompactTree40, hlim, hlimR] at hevL hevR hftcNone
                    have hlistEq := findTreeCollision40_progressive_none cL.toList cR.toList 0
                      (by simpa using hcsLen) (hevL.trans (htrEq.trans hevR.symm)) hftcNone
                    exact Array.toList_inj.mp hlistEq
                  | some cap =>
                    have hlimR : lR.limit = some cap := hlimEq.symm.trans hlim
                    simp only [layoutCompactTree40, hlim, hlimR] at hevL hevR hftcNone
                    have hpads := findTreeCollision40_bounded_none cL cR (depthFor cap) 0
                      (hevL.trans (htrEq.trans hevR.symm)) hftcNone
                    apply Array.ext hcsLen
                    intro i hiL hiR
                    have hiCap : i < 2 ^ depthFor cap :=
                      Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hiL (hcapL cap hlim))
                        (le_two_pow_depthFor cap)
                    have hpi := hpads i hiCap
                    simpa [Nat.zero_add, padded, getElem?_pos, hiL, hiR] using hpi
                have hleavesEq : lL.leaves = lR.leaves := by
                  cases hlvL : lL.leaves with
                  | packed csL =>
                    cases hlvR : lR.leaves with
                    | packed csR =>
                      simp only [layoutChunks40At, hlvL, hlvR, Except.ok.injEq] at hcL hcR
                      subst hcL; subst hcR; exact congrArg Leaves.packed hcEq
                    | nested sR =>
                      simp [hlvL, hlvR, Leaves.isNested] at hkindSame
                  | nested sL =>
                    cases hlvR : lR.leaves with
                    | packed csR =>
                      simp [hlvL, hlvR, Leaves.isNested] at hkindSame
                    | nested sR =>
                      rw [hlvL, hlvR] at hnestNone
                      have hlL' : merkleLayout40 mode shape left = .ok ⟨.nested sL, lL.limit, lL.mixin⟩ := by
                        cases lL; cases hlvL; exact hlL
                      have hlR' : merkleLayout40 mode shape right = .ok ⟨.nested sR, lL.limit, lL.mixin⟩ := by
                        cases lR; cases hlvR; cases hlimEq; cases hmxEq; exact hlR
                      have hmatch := nested_slots_shapes_match sound leftFits rightFits leftSized rightSized hlL' hlR'
                      obtain ⟨mx32L, h32L, _⟩ := merkleLayout_of_merkleLayout40_nested sound leftSized hlL'
                      obtain ⟨mx32R, h32R, _⟩ := merkleLayout_of_merkleLayout40_nested sound rightSized hlR'
                      let f : Option (Desc × Value) → Except Err Bytes := fun slot =>
                        match slot with | none => Except.ok zeroNode40 | some (sh, v) => hashTreeRoot40At mode hash budget sh v
                      simp only [layoutChunks40At, hlvL, hlvR] at hcL hcR
                      change (match sL.mapM (m := Except Err) f with
                        | Except.error e => Except.error e | Except.ok out => Except.ok out.toArray) = .ok cL at hcL
                      change (match sR.mapM (m := Except Err) f with
                        | Except.error e => Except.error e | Except.ok out => Except.ok out.toArray) = .ok cR at hcR
                      cases hmL : sL.mapM (m := Except Err) f with
                      | error e => simp [hmL] at hcL
                      | ok outL =>
                        cases hmR : sR.mapM (m := Except Err) f with
                        | error e => simp [hmR] at hcR
                        | ok outR =>
                          simp only [hmL, hmR, Except.ok.injEq] at hcL hcR
                          subst hcL; subst hcR
                          have houtEq : outL = outR := by simpa using congrArg Array.toList hcEq
                          have hsEq := layoutChunks40At_eq_of_nested_none
                            (fun sh v1 v2 r hn hw' hf1 hf2 hs1 hs2 hr1 hr2 hcol =>
                              extractValueCollision40At_none_eq mode hash budget hn hw' hf1 hf2 hs1 hs2 hr1 hr2 hcol)
                            sL sR outL outR hmatch
                            (fun sh v hm =>
                              let ⟨hf, hw'⟩ := merkleLayout_child_fits sound leftFits leftSized h32L rfl hm
                              ⟨by have := merkleLayout_child_nesting shape left _ h32L sL rfl sh v hm; omega,
                               hw', hf, merkleLayout_child_sized leftSized h32L rfl hm⟩)
                            (fun sh v hm =>
                              let ⟨hf, hw'⟩ := merkleLayout_child_fits sound rightFits rightSized h32R rfl hm
                              ⟨by have := merkleLayout_child_nesting shape right _ h32R sR rfl sh v hm; omega,
                               hw', hf, merkleLayout_child_sized rightSized h32R rfl hm⟩)
                            hmL hmR houtEq hnestNone
                          exact congrArg Leaves.nested hsEq
                have hlayEq : lL = lR := by
                  cases lL; cases lR; simp only [MerkleLayout.mk.injEq]; exact ⟨hleavesEq, hlimEq, hmxEq⟩
                subst hlayEq
                exact merkleLayout40_injective sound leftFits rightFits leftSized rightSized hlL hlR

/-! ## Master Constructive Binding Theorems (All 4 Configurations) -/

/-- **Master SSZ-40 constructive collision-resistance theorem**:
For any packing mode (`padded32` or `packed40`), any 40-byte hash `hash`, any well-formed
SSZ type `shape`, and any two admissible, commitment-sized values `left` and `right` with
equal 40-byte SSZ root: either `left = right`, OR `extractValueCollision40` constructively
returns an explicit 80-byte collision `(a, b)` in `hash`. -/
theorem hashTreeRoot40_binding (mode : PackingMode) (hash : ByteArray → ByteArray)
    (hw : Width40 hash) {shape : Desc} {left right : Value} {root : Bytes}
    (sound : shape.wellFormed = .ok ())
    (leftFits : Fits shape left) (rightFits : Fits shape right)
    (leftSized : CommitmentSized shape left) (rightSized : CommitmentSized shape right)
    (first : hashTreeRoot40 mode hash shape left = .ok root)
    (second : hashTreeRoot40 mode hash shape right = .ok root) :
    left = right ∨
      ∃ a b : ByteArray,
        extractValueCollision40 mode hash shape left right = some (a, b) ∧
        Collision80 hash a b := by
  cases hcol : extractValueCollision40 mode hash shape left right with
  | none =>
    exact .inl (extractValueCollision40At_none_eq mode hash shape.nesting (Nat.le_refl _)
      sound leftFits rightFits leftSized rightSized first second hcol)
  | some pair =>
    exact .inr ⟨pair.1, pair.2, rfl,
      extractValueCollision40At_sound mode hash hw shape.nesting shape left right hcol⟩

/-- Constructive byte-level 80-byte collision extractor for canonical SSZ encodings. -/
def extractBytesCollision40 (mode : PackingMode) (hash : ByteArray → ByteArray)
    (shape : Desc) (bs1 bs2 : Bytes) : Option (ByteArray × ByteArray) :=
  match deserialize shape bs1, deserialize shape bs2 with
  | .ok v1, .ok v2 => extractValueCollision40 mode hash shape v1 v2
  | _, _ => none

/-- **Canonical-bytes SSZ-40 constructive collision-resistance theorem**:
Two canonical byte slices `bs1`, `bs2` accepted by `deserialize shape` with equal 40-byte
SSZ root are byte-for-byte identical, OR `extractBytesCollision40` constructively returns
an explicit 80-byte collision in `hash`. -/
theorem deserialize_hashTreeRoot40_binding (mode : PackingMode) (hash : ByteArray → ByteArray)
    (hw : Width40 hash) {shape : Desc} {bs1 bs2 : Bytes} {v1 v2 : Value} {root : Bytes}
    (sound : shape.wellFormed = .ok ())
    (d1 : deserialize shape bs1 = .ok v1) (d2 : deserialize shape bs2 = .ok v2)
    (s1 : CommitmentSized shape v1) (s2 : CommitmentSized shape v2)
    (r1 : hashTreeRoot40 mode hash shape v1 = .ok root)
    (r2 : hashTreeRoot40 mode hash shape v2 = .ok root) :
    bs1 = bs2 ∨
      ∃ a b : ByteArray,
        extractBytesCollision40 mode hash shape bs1 bs2 = some (a, b) ∧
        Collision80 hash a b := by
  have f1 := fits_of_deserialize shape bs1 v1 d1
  have f2 := fits_of_deserialize shape bs2 v2 d2
  rcases hashTreeRoot40_binding mode hash hw sound f1 f2 s1 s2 r1 r2 with rfl | ⟨a, b, hex, hcol⟩
  · exact .inl (deserialize_injective sound d1 d2)
  · refine .inr ⟨a, b, ?_, hcol⟩
    simp [extractBytesCollision40, d1, d2, hex]

/-! ## Concrete Specializations for All 4 Configurations -/

/-- Configuration 1: `SHAKE256-320` + `padded32`. -/
theorem shake256_padded32_binding {shape : Desc} {left right : Value} {root : Bytes}
    (sound : shape.wellFormed = .ok ())
    (leftFits : Fits shape left) (rightFits : Fits shape right)
    (leftSized : CommitmentSized shape left) (rightSized : CommitmentSized shape right)
    (first : shake256Root40 .padded32 shape left = .ok root)
    (second : shake256Root40 .padded32 shape right = .ok root) :
    left = right ∨
      ∃ a b : ByteArray,
        extractValueCollision40 .padded32 shake256_320Bytes shape left right = some (a, b) ∧
        Collision80 shake256_320Bytes a b :=
  hashTreeRoot40_binding .padded32 shake256_320Bytes shake256_320Bytes_size
    sound leftFits rightFits leftSized rightSized first second

/-- Configuration 2: `SHAKE256-320` + `packed40`. -/
theorem shake256_packed40_binding {shape : Desc} {left right : Value} {root : Bytes}
    (sound : shape.wellFormed = .ok ())
    (leftFits : Fits shape left) (rightFits : Fits shape right)
    (leftSized : CommitmentSized shape left) (rightSized : CommitmentSized shape right)
    (first : shake256Root40 .packed40 shape left = .ok root)
    (second : shake256Root40 .packed40 shape right = .ok root) :
    left = right ∨
      ∃ a b : ByteArray,
        extractValueCollision40 .packed40 shake256_320Bytes shape left right = some (a, b) ∧
        Collision80 shake256_320Bytes a b :=
  hashTreeRoot40_binding .packed40 shake256_320Bytes shake256_320Bytes_size
    sound leftFits rightFits leftSized rightSized first second

/-- Configuration 3: `Keccak-320` (`0x01`) + `padded32`. -/
theorem keccak320_padded32_binding {shape : Desc} {left right : Value} {root : Bytes}
    (sound : shape.wellFormed = .ok ())
    (leftFits : Fits shape left) (rightFits : Fits shape right)
    (leftSized : CommitmentSized shape left) (rightSized : CommitmentSized shape right)
    (first : keccakRoot40 .padded32 shape left = .ok root)
    (second : keccakRoot40 .padded32 shape right = .ok root) :
    left = right ∨
      ∃ a b : ByteArray,
        extractValueCollision40 .padded32 keccak320Bytes shape left right = some (a, b) ∧
        Collision80 keccak320Bytes a b :=
  hashTreeRoot40_binding .padded32 keccak320Bytes keccak320Bytes_size
    sound leftFits rightFits leftSized rightSized first second

/-- Configuration 4: `Keccak-320` (`0x01`) + `packed40`. -/
theorem keccak320_packed40_binding {shape : Desc} {left right : Value} {root : Bytes}
    (sound : shape.wellFormed = .ok ())
    (leftFits : Fits shape left) (rightFits : Fits shape right)
    (leftSized : CommitmentSized shape left) (rightSized : CommitmentSized shape right)
    (first : keccakRoot40 .packed40 shape left = .ok root)
    (second : keccakRoot40 .packed40 shape right = .ok root) :
    left = right ∨
      ∃ a b : ByteArray,
        extractValueCollision40 .packed40 keccak320Bytes shape left right = some (a, b) ∧
        Collision80 keccak320Bytes a b :=
  hashTreeRoot40_binding .packed40 keccak320Bytes keccak320Bytes_size
    sound leftFits rightFits leftSized rightSized first second

/-! ## Nonvacuity Checks (Lean Kernel Verified) -/

/-- Broken all-zero 40-byte hash used solely to verify extractor nonvacuity. -/
def constZeroHash40 (_ : ByteArray) : ByteArray :=
  ⟨Array.replicate 40 0⟩

/-- Concrete container shape used for kernel-verified nonvacuity checks. -/
def nonvacShape40 : Desc :=
  .container ["a", "b"] [.uint 8, .uint 8]

def nonvacLeft40 : Value :=
  .seq [.uint 1, .uint 2]

def nonvacRight40 : Value :=
  .seq [.uint 1, .uint 3]

/-- Boolean check that an extracted pair is a valid 80-byte collision. -/
def isValidCollision80 (hash : ByteArray → ByteArray) : Option (ByteArray × ByteArray) → Bool
  | some (a, b) => a.size == 80 && b.size == 80 && a.data != b.data && (hash a).data == (hash b).data
  | none => false

/-- Nonvacuity for `padded32`: under a broken constant 40-byte hash, the extractor
explicitly produces a valid 80-byte collision witness. -/
private theorem nonvac_wellFormed : nonvacShape40.wellFormed = .ok () := rfl

private theorem nonvac_fits_left : Fits nonvacShape40 nonvacLeft40 := by
  refine Fits.container rfl ?_
  intro p hp
  simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons,
    List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> exact Fits.uint (by decide)

private theorem nonvac_fits_right : Fits nonvacShape40 nonvacRight40 := by
  refine Fits.container rfl ?_
  intro p hp
  simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons,
    List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> exact Fits.uint (by decide)

private theorem nonvac_sized_left : CommitmentSized nonvacShape40 nonvacLeft40 := by
  refine CommitmentSized.container ?_
  intro p hp
  simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons,
    List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> exact CommitmentSized.uint _ _

private theorem nonvac_sized_right : CommitmentSized nonvacShape40 nonvacRight40 := by
  refine CommitmentSized.container ?_
  intro p hp
  simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons,
    List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> exact CommitmentSized.uint _ _

private theorem constZeroHash40_width : Width40 constZeroHash40 := by
  intro _; simp [constZeroHash40, ByteArray.size]

private theorem nonvac_root_eq (mode : PackingMode) (v : Value)
    (hf : Fits nonvacShape40 v) :
    hashTreeRoot40 mode constZeroHash40 nonvacShape40 v = .ok zeroNode40 := by
  cases hf with | @container _ _ vs hlen heach =>
  cases vs with | nil => simp at hlen | cons x xs =>
  cases xs with | nil => simp at hlen | cons y ys =>
  cases ys with | cons _ _ => simp at hlen | nil =>
  have hx := heach (.uint 8, x) (by simp)
  have hy := heach (.uint 8, y) (by simp)
  cases hx with | @uint _ nx hnx =>
  cases hy with | @uint _ ny hny =>
  have h1 := hashTreeRoot40_total mode constZeroHash40 constZeroHash40_width (shape := .uint 8)
    (value := .uint nx) rfl (Fits.uint hnx) (CommitmentSized.uint 8 nx)
  have h2 := hashTreeRoot40_total mode constZeroHash40 constZeroHash40_width (shape := .uint 8)
    (value := .uint ny) rfl (Fits.uint hny) (CommitmentSized.uint 8 ny)
  obtain ⟨r1, hr1, _⟩ := h1
  obtain ⟨r2, hr2, _⟩ := h2
  have hnest : nonvacShape40.nesting = 2 := by decide +kernel
  unfold hashTreeRoot40
  rw [hnest]
  unfold hashTreeRoot40At
  have hlay : merkleLayout40 mode nonvacShape40 (.seq [.uint nx, .uint ny]) =
      .ok (MerkleLayout.nesting [some (.uint 8, .uint nx), some (.uint 8, .uint ny)] (some 2) none) := by
    simp [nonvacShape40, merkleLayout40]
  rw [hlay]
  dsimp only
  have hch : layoutChunks40At mode constZeroHash40 1
      (MerkleLayout.nesting [some (.uint 8, .uint nx), some (.uint 8, .uint ny)] (some 2) none) =
      .ok #[r1, r2] := by
    have hr1' : hashTreeRoot40At mode constZeroHash40 1 (.uint 8) (.uint nx) = .ok r1 := hr1
    have hr2' : hashTreeRoot40At mode constZeroHash40 1 (.uint 8) (.uint ny) = .ok r2 := hr2
    simp only [layoutChunks40At, MerkleLayout.nesting, List.mapM_cons, List.mapM_nil, Bind.bind,
      Except.bind, pure, Except.pure, hr1', hr2']

  rw [hch]
  have hd2 : depthFor 2 = 1 := by decide +kernel
  have hsz : ¬ (2 < (#[r1, r2] : Array Bytes).size) := by simp
  simp only [MerkleLayout.nesting, merkleizeBounded40, hsz, ↓reduceIte, hd2,
    subtreeRoot_halves, combine40, constZeroHash40, zeroNode40, nodeWidth40]

/-- Nonvacuity for `padded32`: under a broken constant 40-byte hash, the extractor
explicitly produces a verified 80-byte collision witness. -/
theorem extractValueCollision40_nonvacuous_padded32 :
    ∃ a b : ByteArray,
      extractValueCollision40 .padded32 constZeroHash40 nonvacShape40 nonvacLeft40 nonvacRight40 = some (a, b) ∧
      Collision80 constZeroHash40 a b := by
  have h := hashTreeRoot40_binding .padded32 constZeroHash40 constZeroHash40_width
    nonvac_wellFormed nonvac_fits_left nonvac_fits_right nonvac_sized_left nonvac_sized_right
    (nonvac_root_eq .padded32 nonvacLeft40 nonvac_fits_left)
    (nonvac_root_eq .padded32 nonvacRight40 nonvac_fits_right)
  rcases h with heq | hcol
  · exfalso; cases heq
  · exact hcol

/-- Nonvacuity for `packed40`: under a broken constant 40-byte hash, the extractor
explicitly produces a verified 80-byte collision witness. -/
theorem extractValueCollision40_nonvacuous_packed40 :
    ∃ a b : ByteArray,
      extractValueCollision40 .packed40 constZeroHash40 nonvacShape40 nonvacLeft40 nonvacRight40 = some (a, b) ∧
      Collision80 constZeroHash40 a b := by
  have h := hashTreeRoot40_binding .packed40 constZeroHash40 constZeroHash40_width
    nonvac_wellFormed nonvac_fits_left nonvac_fits_right nonvac_sized_left nonvac_sized_right
    (nonvac_root_eq .packed40 nonvacLeft40 nonvac_fits_left)
    (nonvac_root_eq .packed40 nonvacRight40 nonvac_fits_right)
  rcases h with heq | hcol
  · exfalso; cases heq
  · exact hcol

end EthLib.Serialization.Ssz
