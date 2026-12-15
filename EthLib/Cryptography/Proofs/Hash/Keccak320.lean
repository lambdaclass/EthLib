module

public import EthLib.Cryptography.Hash.Keccak320
public import EthLib.Cryptography.Proofs.Hash.Keccak

/-!
# Proofs: `Hash.Keccak320`

1. Every 320-bit Keccak/SHAKE digest is 40 bytes (`keccakSponge320Bytes_size`).
2. For any 80-byte input `left || right` (`|left| = |right| = 40`) and any domain byte `suffix`,
   the single-permutation specialization `compress80 suffix left right` equals the general
   sponge `keccakSponge320 suffix (left ++ right)` (`compress80_eq_sponge`).
3. Legacy `keccak320` matches `keccak256` on its first 32 bytes (`keccak320_prefix_eq_keccak256`).
4. `shake256_320Bytes` agrees with `EthLib.Cryptography.Hash.Keccak.shake256 msg 40`.
5. NIST FIPS 202 SHAKE256-320 known-answer tests verified by the Lean kernel.
-/

@[expose] public section

namespace EthLib.Cryptography.Hash.Keccak

open EthLib.Base (byteAtOrZero)

/-- Every 320-bit digest has length 40 bytes. -/
theorem size_keccakSponge320 (suffix : UInt8) (msg : ByteArray) :
    (keccakSponge320 suffix msg).toArray.size = DIGEST_LEN_320 :=
  (keccakSponge320 suffix msg).size_toArray

/-- Every 320-bit `ByteArray` digest has size 40. -/
theorem keccakSponge320Bytes_size (suffix : UInt8) (msg : ByteArray) :
    (keccakSponge320Bytes suffix msg).size = 40 := by
  simp [keccakSponge320Bytes, ByteArray.size, DIGEST_LEN_320]

theorem shake256_320Bytes_size (msg : ByteArray) : (shake256_320Bytes msg).size = 40 :=
  keccakSponge320Bytes_size SHAKE256_SUFFIX msg

theorem keccak320Bytes_size (msg : ByteArray) : (keccak320Bytes msg).size = 40 :=
  keccakSponge320Bytes_size KECCAK_LEGACY_SUFFIX msg

/-- Legacy `keccak320` agrees with `keccak256` on its first 32 bytes. -/
theorem keccak320_prefix_eq_keccak256 (msg : ByteArray) :
    (keccak320 msg).toArray.extract 0 32 = (keccak256 msg).toArray := by
  unfold keccak320 keccakSponge320 spongeAbsorbWith keccak256 keccak256With
    keccak256ToLanesWith Internal.keccak256Read
  simp only [Id.run, Functor.map, Pure.pure, KECCAK_LEGACY_SUFFIX]
  generalize Internal.spongeAbsorb (m := Id) (fun S => S) RATE_256 0x01 msg.size
    (Internal.laneAt msg) = S
  apply Array.ext
  · simp [squeeze320, Lanes4.bytes, Internal.squeezeLanes256, DIGEST_LEN_256]
  · intro i h1 h2
    have hi : i < 32 := by simpa [DIGEST_LEN_256] using h2
    rw [Array.getElem_extract]
    simp only [Nat.zero_add]
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
        i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨
        i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨
        i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 by omega)
      with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
           rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
           rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
           rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem squeezeBytes_step (f : State → State) (n p : Nat) (S : State) (out : ByteArray)
    (hp : p + 1 < RATE_256) :
    Internal.squeezeBytes f RATE_256 (n + 1) S p out =
      Internal.squeezeBytes f RATE_256 n S (p + 1) (out.push (S.byte p)) := by
  conv_lhs => unfold Internal.squeezeBytes
  simp [hp]

private theorem squeezeBytes_lt_rate_list (f : State → State) (n p : Nat) (S : State)
    (out : ByteArray) (h : p + n < RATE_256) :
    (Internal.squeezeBytes f RATE_256 n S p out).data.toList =
      out.data.toList ++ List.ofFn (n := n) (fun j => S.byte (p + j.val)) := by
  induction n generalizing p out with
  | zero =>
    unfold Internal.squeezeBytes
    simp
  | succ n ih =>
    rw [squeezeBytes_step f n p S out (by omega),
      ih (p + 1) (out.push (S.byte p)) (by omega)]
    simp only [ByteArray.data_push, Array.toList_push, List.append_assoc, List.singleton_append,
      List.ofFn_succ, Fin.val_zero, Fin.val_succ, Nat.add_zero]
    congr 1; congr 1; congr 1; funext j; congr 1; omega

private theorem squeeze320_getElem_eq_byte (S : State) : ∀ (k : Nat) (hk : k < 40),
    (squeeze320 S).toArray.toList[k]'(by simpa [squeeze320, DIGEST_LEN_320] using hk) = S.byte k
  | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | 4, _ => rfl
  | 5, _ => rfl | 6, _ => rfl | 7, _ => rfl | 8, _ => rfl | 9, _ => rfl
  | 10, _ => rfl | 11, _ => rfl | 12, _ => rfl | 13, _ => rfl | 14, _ => rfl
  | 15, _ => rfl | 16, _ => rfl | 17, _ => rfl | 18, _ => rfl | 19, _ => rfl
  | 20, _ => rfl | 21, _ => rfl | 22, _ => rfl | 23, _ => rfl | 24, _ => rfl
  | 25, _ => rfl | 26, _ => rfl | 27, _ => rfl | 28, _ => rfl | 29, _ => rfl
  | 30, _ => rfl | 31, _ => rfl | 32, _ => rfl | 33, _ => rfl | 34, _ => rfl
  | 35, _ => rfl | 36, _ => rfl | 37, _ => rfl | 38, _ => rfl | 39, _ => rfl
  | k + 40, hk => absurd hk (by omega)

private theorem squeeze320_eq_squeezeBytes (S : State) :
    (ByteArray.mk (squeeze320 S).toArray) =
      Internal.squeezeBytes keccakF RATE_256 40 S 0 (ByteArray.emptyWithCapacity 40) := by
  apply ByteArray.ext
  apply Array.toList_inj.mp
  rw [squeezeBytes_lt_rate_list keccakF 40 0 S (ByteArray.emptyWithCapacity 40) (by decide)]
  simp only [show (ByteArray.emptyWithCapacity 40).data.toList = [] from rfl, List.nil_append]
  apply List.ext_getElem (by simp [squeeze320])
  intro i h1 h2
  simp only [List.getElem_ofFn, Nat.zero_add]
  exact squeeze320_getElem_eq_byte S i (by simpa [squeeze320] using h1)

/-- `shake256_320Bytes` matches `shake256 msg 40`. -/
theorem shake256_320Bytes_eq_shake256 (msg : ByteArray) :
    shake256_320Bytes msg = shake256 msg 40 :=
  squeeze320_eq_squeezeBytes _

/-! ## Single-permutation equivalence for 80-byte inputs -/

private theorem byteAtOrZero_append_left (a b : ByteArray) (i : Nat) (h : i < a.size) :
    byteAtOrZero (a ++ b) i = byteAtOrZero a i := by
  unfold byteAtOrZero
  have h1 : i < (a ++ b).size := by rw [ByteArray.size_append]; omega
  simp only [h1, h, ↓reduceDIte]
  exact ByteArray.getElem_append_left h

private theorem byteAtOrZero_append_right (a b : ByteArray) (i : Nat) (h : a.size ≤ i) :
    byteAtOrZero (a ++ b) i = byteAtOrZero b (i - a.size) := by
  unfold byteAtOrZero
  by_cases hb : i - a.size < b.size
  · have h1 : i < (a ++ b).size := by rw [ByteArray.size_append]; omega
    simp only [h1, hb, ↓reduceDIte]
    exact ByteArray.getElem_append_right h
  · have h1 : ¬ (i < (a ++ b).size) := by rw [ByteArray.size_append]; omega
    simp only [h1, hb, ↓reduceDIte]

private theorem byteAtOrZero_vec40 (v : Vector UInt8 40) (i : Nat) (hi : i < 40) :
    byteAtOrZero ⟨v.toArray⟩ i = v[i] := by
  unfold byteAtOrZero
  have hsz : (ByteArray.mk v.toArray).size = 40 := by simp [ByteArray.size]
  have hlt : i < (ByteArray.mk v.toArray).size := by omega
  simp only [hlt, ↓reduceDIte]
  rfl

private theorem byteAtOrZero_concat80_left (left right : Vector UInt8 40) (i : Nat) (hi : i < 40) :
    byteAtOrZero (⟨left.toArray⟩ ++ ⟨right.toArray⟩) i = left[i] := by
  have hsz : (ByteArray.mk left.toArray).size = 40 := by simp [ByteArray.size]
  rw [byteAtOrZero_append_left _ _ i (by omega)]
  exact byteAtOrZero_vec40 left i hi

private theorem byteAtOrZero_concat80_right (left right : Vector UInt8 40) (i : Nat)
    (hlo : 40 ≤ i) (hhi : i < 80) :
    byteAtOrZero (⟨left.toArray⟩ ++ ⟨right.toArray⟩) i = right[i - 40] := by
  have hsz : (ByteArray.mk left.toArray).size = 40 := by simp [ByteArray.size]
  rw [byteAtOrZero_append_right _ _ i (by omega), hsz]
  exact byteAtOrZero_vec40 right (i - 40) (by omega)

private theorem byteAtOrZero_concat80_past (left right : Vector UInt8 40) (i : Nat) (hge : 80 ≤ i) :
    byteAtOrZero (⟨left.toArray⟩ ++ ⟨right.toArray⟩) i = 0 := by
  unfold byteAtOrZero
  have hsz : (ByteArray.mk left.toArray ++ ByteArray.mk right.toArray).size = 80 := by
    simp [ByteArray.size]
  have hnot : ¬ (i < (ByteArray.mk left.toArray ++ ByteArray.mk right.toArray).size) := by omega
  simp only [hnot, ↓reduceDIte]

private theorem laneAt_concat80_left (left right : Vector UInt8 40) (idx : Fin 5) :
    Internal.laneAt (⟨left.toArray⟩ ++ ⟨right.toArray⟩) (8 * idx.val) = vecLane40 left idx := by
  unfold Internal.laneAt vecLane40
  rw [byteAtOrZero_concat80_left left right (8 * idx.val) (by omega),
      byteAtOrZero_concat80_left left right (8 * idx.val + 1) (by omega),
      byteAtOrZero_concat80_left left right (8 * idx.val + 2) (by omega),
      byteAtOrZero_concat80_left left right (8 * idx.val + 3) (by omega),
      byteAtOrZero_concat80_left left right (8 * idx.val + 4) (by omega),
      byteAtOrZero_concat80_left left right (8 * idx.val + 5) (by omega),
      byteAtOrZero_concat80_left left right (8 * idx.val + 6) (by omega),
      byteAtOrZero_concat80_left left right (8 * idx.val + 7) (by omega)]

private theorem laneAt_concat80_right (left right : Vector UInt8 40) (idx : Fin 5) :
    Internal.laneAt (⟨left.toArray⟩ ++ ⟨right.toArray⟩) (40 + 8 * idx.val) = vecLane40 right idx := by
  unfold Internal.laneAt vecLane40
  rw [byteAtOrZero_concat80_right left right (40 + 8 * idx.val) (by omega) (by omega),
      byteAtOrZero_concat80_right left right (40 + 8 * idx.val + 1) (by omega) (by omega),
      byteAtOrZero_concat80_right left right (40 + 8 * idx.val + 2) (by omega) (by omega),
      byteAtOrZero_concat80_right left right (40 + 8 * idx.val + 3) (by omega) (by omega),
      byteAtOrZero_concat80_right left right (40 + 8 * idx.val + 4) (by omega) (by omega),
      byteAtOrZero_concat80_right left right (40 + 8 * idx.val + 5) (by omega) (by omega),
      byteAtOrZero_concat80_right left right (40 + 8 * idx.val + 6) (by omega) (by omega),
      byteAtOrZero_concat80_right left right (40 + 8 * idx.val + 7) (by omega) (by omega)]
  have h0 : 40 + 8 * idx.val - 40 = 8 * idx.val := by omega
  have h1 : 40 + 8 * idx.val + 1 - 40 = 8 * idx.val + 1 := by omega
  have h2 : 40 + 8 * idx.val + 2 - 40 = 8 * idx.val + 2 := by omega
  have h3 : 40 + 8 * idx.val + 3 - 40 = 8 * idx.val + 3 := by omega
  have h4 : 40 + 8 * idx.val + 4 - 40 = 8 * idx.val + 4 := by omega
  have h5 : 40 + 8 * idx.val + 5 - 40 = 8 * idx.val + 5 := by omega
  have h6 : 40 + 8 * idx.val + 6 - 40 = 8 * idx.val + 6 := by omega
  have h7 : 40 + 8 * idx.val + 7 - 40 = 8 * idx.val + 7 := by omega
  simp only [h0, h1, h2, h3, h4, h5, h6, h7]

private theorem laneAt_concat80_zero (left right : Vector UInt8 40) (off : Nat) (hge : 80 ≤ off) :
    Internal.laneAt (⟨left.toArray⟩ ++ ⟨right.toArray⟩) off = 0 := by
  unfold Internal.laneAt
  rw [byteAtOrZero_concat80_past left right off (by omega),
      byteAtOrZero_concat80_past left right (off + 1) (by omega),
      byteAtOrZero_concat80_past left right (off + 2) (by omega),
      byteAtOrZero_concat80_past left right (off + 3) (by omega),
      byteAtOrZero_concat80_past left right (off + 4) (by omega),
      byteAtOrZero_concat80_past left right (off + 5) (by omega),
      byteAtOrZero_concat80_past left right (off + 6) (by omega),
      byteAtOrZero_concat80_past left right (off + 7) (by omega)]
  decide +kernel

private theorem stateBeforeLastPermutation_80 (suffix : UInt8) (left right : Vector UInt8 40) :
    Id.run (Internal.stateBeforeLastPermutation (fun S => pure (keccakF S)) RATE_256 suffix 80
      (Internal.laneAt (⟨left.toArray⟩ ++ ⟨right.toArray⟩))) =
      compress80State suffix left right := by
  unfold Internal.stateBeforeLastPermutation RATE_256
  simp only [show (80 : Nat) / 136 = 0 by decide, show (80 : Nat) % 136 = 80 by decide,
    show 136 * 0 = 0 by decide, show 136 - 1 = 135 by decide,
    Internal.absorbBlocks, Id.run, Pure.pure, Bind.bind]
  unfold Internal.absorbBlock Internal.blockLane Internal.xorBlockByte State.zero State.xorLane
    compress80State
  have hl0 : Internal.laneAt (⟨left.toArray⟩ ++ ⟨right.toArray⟩) 0 = vecLane40 left ⟨0, by decide⟩ :=
    laneAt_concat80_left left right ⟨0, by decide⟩
  have hl1 : Internal.laneAt (⟨left.toArray⟩ ++ ⟨right.toArray⟩) 8 = vecLane40 left ⟨1, by decide⟩ :=
    laneAt_concat80_left left right ⟨1, by decide⟩
  have hl2 : Internal.laneAt (⟨left.toArray⟩ ++ ⟨right.toArray⟩) 16 = vecLane40 left ⟨2, by decide⟩ :=
    laneAt_concat80_left left right ⟨2, by decide⟩
  have hl3 : Internal.laneAt (⟨left.toArray⟩ ++ ⟨right.toArray⟩) 24 = vecLane40 left ⟨3, by decide⟩ :=
    laneAt_concat80_left left right ⟨3, by decide⟩
  have hl4 : Internal.laneAt (⟨left.toArray⟩ ++ ⟨right.toArray⟩) 32 = vecLane40 left ⟨4, by decide⟩ :=
    laneAt_concat80_left left right ⟨4, by decide⟩
  have hr0 : Internal.laneAt (⟨left.toArray⟩ ++ ⟨right.toArray⟩) 40 = vecLane40 right ⟨0, by decide⟩ :=
    laneAt_concat80_right left right ⟨0, by decide⟩
  have hr1 : Internal.laneAt (⟨left.toArray⟩ ++ ⟨right.toArray⟩) 48 = vecLane40 right ⟨1, by decide⟩ :=
    laneAt_concat80_right left right ⟨1, by decide⟩
  have hr2 : Internal.laneAt (⟨left.toArray⟩ ++ ⟨right.toArray⟩) 56 = vecLane40 right ⟨2, by decide⟩ :=
    laneAt_concat80_right left right ⟨2, by decide⟩
  have hr3 : Internal.laneAt (⟨left.toArray⟩ ++ ⟨right.toArray⟩) 64 = vecLane40 right ⟨3, by decide⟩ :=
    laneAt_concat80_right left right ⟨3, by decide⟩
  have hr4 : Internal.laneAt (⟨left.toArray⟩ ++ ⟨right.toArray⟩) 72 = vecLane40 right ⟨4, by decide⟩ :=
    laneAt_concat80_right left right ⟨4, by decide⟩
  have hz10 := laneAt_concat80_zero left right 80 (by decide)
  have hz11 := laneAt_concat80_zero left right 88 (by decide)
  have hz12 := laneAt_concat80_zero left right 96 (by decide)
  have hz13 := laneAt_concat80_zero left right 104 (by decide)
  have hz14 := laneAt_concat80_zero left right 112 (by decide)
  have hz15 := laneAt_concat80_zero left right 120 (by decide)
  have hz16 := laneAt_concat80_zero left right 128 (by decide)
  simp only [show 0 + 8 * 0 = 0 by decide, show 0 + 8 * 1 = 8 by decide,
    show 0 + 8 * 2 = 16 by decide, show 0 + 8 * 3 = 24 by decide,
    show 0 + 8 * 4 = 32 by decide, show 0 + 8 * 5 = 40 by decide,
    show 0 + 8 * 6 = 48 by decide, show 0 + 8 * 7 = 56 by decide,
    show 0 + 8 * 8 = 64 by decide, show 0 + 8 * 9 = 72 by decide,
    show 0 + 8 * 10 = 80 by decide, show 0 + 8 * 11 = 88 by decide,
    show 0 + 8 * 12 = 96 by decide, show 0 + 8 * 13 = 104 by decide,
    show 0 + 8 * 14 = 112 by decide, show 0 + 8 * 15 = 120 by decide,
    show 0 + 8 * 16 = 128 by decide,
    show (80 : Nat) / 8 = 10 by decide, show (80 : Nat) % 8 = 0 by decide,
    show (135 : Nat) / 8 = 16 by decide, show (135 : Nat) % 8 = 7 by decide,
    hl0, hl1, hl2, hl3, hl4, hr0, hr1, hr2, hr3, hr4,
    hz10, hz11, hz12, hz13, hz14, hz15, hz16]
  have hsh0 : suffix.toUInt64 <<< (0 : UInt64) = suffix.toUInt64 := by
    cases suffix; simp [UInt64.shiftLeft_zero]
  simp [hsh0]

/-- Single-permutation 80-byte compression equals the full 320-bit sponge on `left || right`. -/
theorem compress80_eq_sponge (suffix : UInt8) (left right : Vector UInt8 40) :
    compress80 suffix left right =
      keccakSponge320 suffix (⟨left.toArray⟩ ++ ⟨right.toArray⟩) := by
  unfold compress80 keccakSponge320 spongeAbsorbWith Internal.spongeAbsorb
  have hsz : (ByteArray.mk left.toArray ++ ByteArray.mk right.toArray).size = 80 := by
    simp [ByteArray.size]
  rw [hsz]
  have hst := stateBeforeLastPermutation_80 suffix left right
  simp only [Id.run, Bind.bind, Pure.pure] at hst ⊢
  rw [hst]

/-- Single-permutation SHAKE256-320 compression equals `shake256_320 (left ++ right)`. -/
theorem compress80_shake256_eq (left right : Vector UInt8 40) :
    compress80 SHAKE256_SUFFIX left right =
      shake256_320 (⟨left.toArray⟩ ++ ⟨right.toArray⟩) :=
  compress80_eq_sponge SHAKE256_SUFFIX left right

/-- Single-permutation Keccak-320 compression equals `keccak320 (left ++ right)`. -/
theorem compress80_keccak_eq (left right : Vector UInt8 40) :
    compress80 KECCAK_LEGACY_SUFFIX left right =
      keccak320 (⟨left.toArray⟩ ++ ⟨right.toArray⟩) :=
  compress80_eq_sponge KECCAK_LEGACY_SUFFIX left right

/-! ## Known-answer tests (FIPS 202 SHAKE256-320 & Keccak-320) -/

/-- NIST FIPS 202 SHAKE256("", 320). -/
theorem shake256_320_empty_kat :
    shake256_320Bytes ByteArray.empty =
      ⟨#[0x46, 0xb9, 0xdd, 0x2b, 0x0b, 0xa8, 0x8d, 0x13,
         0x23, 0x3b, 0x3f, 0xeb, 0x74, 0x3e, 0xeb, 0x24,
         0x3f, 0xcd, 0x52, 0xea, 0x62, 0xb8, 0x1b, 0x82,
         0xb5, 0x0c, 0x27, 0x64, 0x6e, 0xd5, 0x76, 0x2f,
         0xd7, 0x5d, 0xc4, 0xdd, 0xd8, 0xc0, 0xf2, 0x00]⟩ := by
  decide +kernel

/-- NIST FIPS 202 SHAKE256("abc", 320). -/
theorem shake256_320_abc_kat :
    shake256_320Bytes ⟨#[0x61, 0x62, 0x63]⟩ =
      ⟨#[0x48, 0x33, 0x66, 0x60, 0x13, 0x60, 0xa8, 0x77,
         0x1c, 0x68, 0x63, 0x08, 0x0c, 0xc4, 0x11, 0x4d,
         0x8d, 0xb4, 0x45, 0x30, 0xf8, 0xf1, 0xe1, 0xee,
         0x4f, 0x94, 0xea, 0x37, 0xe7, 0x8b, 0x57, 0x39,
         0xd5, 0xa1, 0x5b, 0xef, 0x18, 0x6a, 0x53, 0x86]⟩ := by
  decide +kernel

/-- SHAKE256(0x00^80, 320), the level-1 zero hash of a 40-byte SSZ Merkle tree. -/
theorem shake256_320_zeros80_kat :
    shake256_320Bytes ⟨Array.replicate 80 0⟩ =
      ⟨#[0xe2, 0x37, 0x05, 0xe0, 0x03, 0xf4, 0x5d, 0x69,
         0x5b, 0x63, 0xc3, 0xe8, 0x7a, 0xb8, 0xfd, 0xc8,
         0x22, 0x6b, 0x49, 0x3e, 0x61, 0xc4, 0x2d, 0xf9,
         0x23, 0xcc, 0x0f, 0x03, 0xb5, 0x53, 0xaa, 0xaf,
         0xeb, 0x3e, 0x73, 0xf6, 0xee, 0xbb, 0xc3, 0x99]⟩ := by
  decide +kernel

/-- SHAKE256([0x00, 0x01, ..., 0x4f], 320) 80-byte sequential known-answer test. -/
theorem shake256_320_seq80_kat :
    shake256_320Bytes ⟨Array.ofFn (n := 80) fun i => UInt8.ofNat i.val⟩ =
      ⟨#[0xc2, 0xa1, 0x1a, 0x26, 0x51, 0x3b, 0xc8, 0x6d,
         0x62, 0x51, 0xbb, 0x14, 0xda, 0x1e, 0x7d, 0xd6,
         0x54, 0xe1, 0x07, 0x2d, 0xaa, 0x0b, 0xc8, 0xf0,
         0x6e, 0xad, 0xc4, 0xe6, 0xbf, 0x0d, 0x5a, 0x50,
         0xca, 0x54, 0x79, 0x05, 0x45, 0xb0, 0xf2, 0xf9]⟩ := by
  decide +kernel

/-- Keccak-320(0x00^80) (domain 0x01, capacity 512 bits). -/
theorem keccak320_zeros80_kat :
    keccak320Bytes ⟨Array.replicate 80 0⟩ =
      ⟨#[0x3a, 0x70, 0x93, 0x01, 0xf7, 0xea, 0xfe, 0x91,
         0x7c, 0x7a, 0x06, 0xe2, 0x09, 0xb0, 0x77, 0xa9,
         0xf3, 0x94, 0x27, 0x99, 0xfb, 0x24, 0xb9, 0x13,
         0x40, 0x76, 0x74, 0xa4, 0xc1, 0x48, 0x58, 0x93,
         0x06, 0xc3, 0x24, 0xce, 0xb1, 0xe0, 0x49, 0x88]⟩ := by
  decide +kernel

end EthLib.Cryptography.Hash.Keccak
