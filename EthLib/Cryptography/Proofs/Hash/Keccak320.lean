module

public import EthLib.Cryptography.Hash.Keccak320
public import EthLib.Cryptography.Proofs.Hash.Keccak256

/-!
# Proofs: `Hash.Keccak320`

1. Every 320-bit Keccak/SHAKE digest is 40 bytes (`keccakSponge320Bytes_size`).
2. For any 80-byte input `left || right` (`|left| = |right| = 40`) and any domain byte `suffix`,
   the single-permutation specialization `compress80 suffix left right` equals the general
   sponge `keccakSponge320 suffix (left ++ right)` (`compress80_eq_sponge`).
3. Legacy `keccak320` matches `keccak256` on its first 32 bytes (`keccak320_prefix_eq_keccak256`).
4. NIST FIPS 202 SHAKE256-320 known-answer tests verified by the Lean kernel.
-/

@[expose] public section

namespace EthLib.Cryptography.Hash.Keccak

open EthLib.Base (byteAt)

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

/-- Legacy `paddingWith 0x01` is identical to `padding`. -/
theorem paddingWith_legacy (rate len : Nat) :
    paddingWith KECCAK_LEGACY_SUFFIX rate len = padding rate len := rfl

/-- Legacy `keccak320` agrees with `keccak256` on its first 32 bytes. -/
theorem keccak320_prefix_eq_keccak256 (msg : ByteArray) :
    (keccak320 msg).toArray.extract 0 32 = (keccak256 msg).toArray := by
  have hst : spongeAbsorbWith KECCAK_LEGACY_SUFFIX keccakF RATE msg =
      spongeAbsorb keccakF RATE msg := rfl
  simp only [keccak320, keccakSponge320, keccak256, hst]
  generalize spongeAbsorb keccakF RATE msg = S
  apply Array.ext
  · simp [squeeze320, DIGEST_LEN]
  · intro i h1 h2
    have hi : i < 32 := by simpa [DIGEST_LEN] using h2
    rw [Array.getElem_extract]
    simp only [Nat.zero_add]
    have hfin : i < 32 := hi
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
        i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨
        i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨
        i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 by omega)
      with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
           rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
           rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
           rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-! ## Single-permutation equivalence for 80-byte inputs -/

private theorem byteAt_append_left (a b : ByteArray) (i : Nat) (h : i < a.size) :
    byteAt (a ++ b) i = byteAt a i := by
  unfold byteAt
  have h1 : i < (a ++ b).size := by rw [ByteArray.size_append]; omega
  simp only [h1, h, ↓reduceDIte]
  exact ByteArray.getElem_append_left h

private theorem byteAt_append_right (a b : ByteArray) (i : Nat) (h : a.size ≤ i) :
    byteAt (a ++ b) i = byteAt b (i - a.size) := by
  unfold byteAt
  by_cases hb : i - a.size < b.size
  · have h1 : i < (a ++ b).size := by rw [ByteArray.size_append]; omega
    simp only [h1, hb, ↓reduceDIte]
    exact ByteArray.getElem_append_right h
  · have h1 : ¬ (i < (a ++ b).size) := by rw [ByteArray.size_append]; omega
    simp only [h1, hb, ↓reduceDIte]

private theorem paddingWith_80_byte (suffix : UInt8) (j : Nat) (hj : j < 56) :
    byteAt (paddingWith suffix RATE 80) j =
      if j = 0 then suffix else if j = 55 then 0x80 else 0 := by
  have hpad : paddingWith suffix RATE 80 =
      ⟨((Array.replicate 56 (0 : UInt8)).modify 0 (· ||| suffix)).modify 55 (· ||| 0x80)⟩ := by
    rfl
  rw [hpad]
  unfold byteAt
  have hsz : (((Array.replicate 56 (0 : UInt8)).modify 0 (· ||| suffix)).modify 55 (· ||| 0x80)).size = 56 := by
    simp
  have hlt : j < (ByteArray.mk (((Array.replicate 56 (0 : UInt8)).modify 0 (· ||| suffix)).modify 55 (· ||| 0x80))).size := by
    simpa [ByteArray.size] using (hsz ▸ hj)
  simp only [hlt, ↓reduceDIte]
  show (((Array.replicate 56 (0 : UInt8)).modify 0 (· ||| suffix)).modify 55 (· ||| 0x80))[j] = _
  rw [Array.getElem_modify, Array.getElem_modify, Array.getElem_replicate]
  by_cases h55 : 55 = j
  · subst h55
    simp
  · by_cases h0 : 0 = j
    · subst h0
      simp
    · have h0' : j ≠ 0 := Ne.symm h0
      have h55' : j ≠ 55 := Ne.symm h55
      simp [h55, h0, h55', h0']

private theorem byteAt_pad80 (suffix : UInt8) (left right : Vector UInt8 40) (i : Nat) (hi : i < 136) :
    byteAt (padWith suffix RATE (⟨left.toArray⟩ ++ ⟨right.toArray⟩)) i =
      if h1 : i < 40 then left[i]
      else if h2 : i < 80 then right[i - 40]
      else if i = 80 then suffix
      else if i = 135 then 0x80
      else 0 := by
  have hlsz : (ByteArray.mk left.toArray).size = 40 := by simp [ByteArray.size]
  have hrsz : (ByteArray.mk right.toArray).size = 40 := by simp [ByteArray.size]
  have hmsz : (ByteArray.mk left.toArray ++ ByteArray.mk right.toArray).size = 80 := by
    rw [ByteArray.size_append, hlsz, hrsz]
  unfold padWith
  rw [hmsz]
  by_cases h1 : i < 40
  · have hm : i < (ByteArray.mk left.toArray ++ ByteArray.mk right.toArray).size := by omega
    rw [byteAt_append_left _ _ _ hm, byteAt_append_left _ _ _ (by omega)]
    simp only [h1, ↓reduceDIte, byteAt, hlsz]
    rfl
  · by_cases h2 : i < 80
    · have hm : i < (ByteArray.mk left.toArray ++ ByteArray.mk right.toArray).size := by omega
      rw [byteAt_append_left _ _ _ hm, byteAt_append_right _ _ _ (by omega)]
      simp only [h1, h2, ↓reduceDIte, hlsz, byteAt, hrsz]
      have hsub : i - 40 < 40 := by omega
      simp only [hsub, ↓reduceDIte]
      rfl
    · rw [byteAt_append_right _ _ _ (by omega)]
      rw [hmsz, paddingWith_80_byte suffix (i - 80) (by omega)]
      simp only [h1, h2, ↓reduceDIte]
      by_cases h80 : i = 80
      · subst h80; simp
      · by_cases h135 : i = 135
        · subst h135; simp
        · have hs0 : i - 80 ≠ 0 := by omega
          have hs55 : i - 80 ≠ 55 := by omega
          simp [h80, h135, hs0, hs55]

private theorem laneAt_pad80_left (suffix : UInt8) (left right : Vector UInt8 40) (idx : Fin 5) :
    Internal.laneAt (padWith suffix RATE (⟨left.toArray⟩ ++ ⟨right.toArray⟩)) (8 * idx.val) =
      vecLane40 left idx := by
  unfold Internal.laneAt vecLane40
  have h0 : 8 * idx.val < 40 := by omega
  have h1 : 8 * idx.val + 1 < 40 := by omega
  have h2 : 8 * idx.val + 2 < 40 := by omega
  have h3 : 8 * idx.val + 3 < 40 := by omega
  have h4 : 8 * idx.val + 4 < 40 := by omega
  have h5 : 8 * idx.val + 5 < 40 := by omega
  have h6 : 8 * idx.val + 6 < 40 := by omega
  have h7 : 8 * idx.val + 7 < 40 := by omega
  rw [byteAt_pad80 suffix left right (8 * idx.val) (by omega),
      byteAt_pad80 suffix left right (8 * idx.val + 1) (by omega),
      byteAt_pad80 suffix left right (8 * idx.val + 2) (by omega),
      byteAt_pad80 suffix left right (8 * idx.val + 3) (by omega),
      byteAt_pad80 suffix left right (8 * idx.val + 4) (by omega),
      byteAt_pad80 suffix left right (8 * idx.val + 5) (by omega),
      byteAt_pad80 suffix left right (8 * idx.val + 6) (by omega),
      byteAt_pad80 suffix left right (8 * idx.val + 7) (by omega)]
  simp only [h0, h1, h2, h3, h4, h5, h6, h7, ↓reduceDIte]

private theorem laneAt_pad80_right (suffix : UInt8) (left right : Vector UInt8 40) (idx : Fin 5) :
    Internal.laneAt (padWith suffix RATE (⟨left.toArray⟩ ++ ⟨right.toArray⟩)) (8 * (idx.val + 5)) =
      vecLane40 right idx := by
  unfold Internal.laneAt vecLane40
  have h0a : ¬ (8 * (idx.val + 5) < 40) := by omega
  have h1a : ¬ (8 * (idx.val + 5) + 1 < 40) := by omega
  have h2a : ¬ (8 * (idx.val + 5) + 2 < 40) := by omega
  have h3a : ¬ (8 * (idx.val + 5) + 3 < 40) := by omega
  have h4a : ¬ (8 * (idx.val + 5) + 4 < 40) := by omega
  have h5a : ¬ (8 * (idx.val + 5) + 5 < 40) := by omega
  have h6a : ¬ (8 * (idx.val + 5) + 6 < 40) := by omega
  have h7a : ¬ (8 * (idx.val + 5) + 7 < 40) := by omega
  have h0b : 8 * (idx.val + 5) < 80 := by omega
  have h1b : 8 * (idx.val + 5) + 1 < 80 := by omega
  have h2b : 8 * (idx.val + 5) + 2 < 80 := by omega
  have h3b : 8 * (idx.val + 5) + 3 < 80 := by omega
  have h4b : 8 * (idx.val + 5) + 4 < 80 := by omega
  have h5b : 8 * (idx.val + 5) + 5 < 80 := by omega
  have h6b : 8 * (idx.val + 5) + 6 < 80 := by omega
  have h7b : 8 * (idx.val + 5) + 7 < 80 := by omega
  rw [byteAt_pad80 suffix left right (8 * (idx.val + 5)) (by omega),
      byteAt_pad80 suffix left right (8 * (idx.val + 5) + 1) (by omega),
      byteAt_pad80 suffix left right (8 * (idx.val + 5) + 2) (by omega),
      byteAt_pad80 suffix left right (8 * (idx.val + 5) + 3) (by omega),
      byteAt_pad80 suffix left right (8 * (idx.val + 5) + 4) (by omega),
      byteAt_pad80 suffix left right (8 * (idx.val + 5) + 5) (by omega),
      byteAt_pad80 suffix left right (8 * (idx.val + 5) + 6) (by omega),
      byteAt_pad80 suffix left right (8 * (idx.val + 5) + 7) (by omega)]
  simp only [h0a, h1a, h2a, h3a, h4a, h5a, h6a, h7a,
             h0b, h1b, h2b, h3b, h4b, h5b, h6b, h7b, ↓reduceDIte]
  have e0 : 8 * (idx.val + 5) - 40 = 8 * idx.val := by omega
  have e1 : 8 * (idx.val + 5) + 1 - 40 = 8 * idx.val + 1 := by omega
  have e2 : 8 * (idx.val + 5) + 2 - 40 = 8 * idx.val + 2 := by omega
  have e3 : 8 * (idx.val + 5) + 3 - 40 = 8 * idx.val + 3 := by omega
  have e4 : 8 * (idx.val + 5) + 4 - 40 = 8 * idx.val + 4 := by omega
  have e5 : 8 * (idx.val + 5) + 5 - 40 = 8 * idx.val + 5 := by omega
  have e6 : 8 * (idx.val + 5) + 6 - 40 = 8 * idx.val + 6 := by omega
  have e7 : 8 * (idx.val + 5) + 7 - 40 = 8 * idx.val + 7 := by omega
  simp only [e0, e1, e2, e3, e4, e5, e6, e7]

private theorem laneAt_pad80_10 (suffix : UInt8) (left right : Vector UInt8 40) :
    Internal.laneAt (padWith suffix RATE (⟨left.toArray⟩ ++ ⟨right.toArray⟩)) 80 =
      suffix.toUInt64 := by
  unfold Internal.laneAt
  rw [byteAt_pad80 suffix left right 80 (by omega),
      byteAt_pad80 suffix left right 81 (by omega),
      byteAt_pad80 suffix left right 82 (by omega),
      byteAt_pad80 suffix left right 83 (by omega),
      byteAt_pad80 suffix left right 84 (by omega),
      byteAt_pad80 suffix left right 85 (by omega),
      byteAt_pad80 suffix left right 86 (by omega),
      byteAt_pad80 suffix left right 87 (by omega)]
  simp only [show ¬ (80 < 40) by decide, show ¬ (80 < 80) by decide,
    show ¬ (81 < 40) by decide, show ¬ (81 < 80) by decide, show 81 ≠ 80 by decide, show 81 ≠ 135 by decide,
    show ¬ (82 < 40) by decide, show ¬ (82 < 80) by decide, show 82 ≠ 80 by decide, show 82 ≠ 135 by decide,
    show ¬ (83 < 40) by decide, show ¬ (83 < 80) by decide, show 83 ≠ 80 by decide, show 83 ≠ 135 by decide,
    show ¬ (84 < 40) by decide, show ¬ (84 < 80) by decide, show 84 ≠ 80 by decide, show 84 ≠ 135 by decide,
    show ¬ (85 < 40) by decide, show ¬ (85 < 80) by decide, show 85 ≠ 80 by decide, show 85 ≠ 135 by decide,
    show ¬ (86 < 40) by decide, show ¬ (86 < 80) by decide, show 86 ≠ 80 by decide, show 86 ≠ 135 by decide,
    show ¬ (87 < 40) by decide, show ¬ (87 < 80) by decide, show 87 ≠ 80 by decide, show 87 ≠ 135 by decide,
    ↓reduceDIte, ↓reduceIte]
  simp

private theorem laneAt_pad80_zero (suffix : UInt8) (left right : Vector UInt8 40)
    (k : Nat) (hk1 : 11 ≤ k) (hk2 : k ≤ 15) :
    Internal.laneAt (padWith suffix RATE (⟨left.toArray⟩ ++ ⟨right.toArray⟩)) (8 * k) = 0 := by
  unfold Internal.laneAt
  rw [byteAt_pad80 suffix left right (8 * k) (by omega),
      byteAt_pad80 suffix left right (8 * k + 1) (by omega),
      byteAt_pad80 suffix left right (8 * k + 2) (by omega),
      byteAt_pad80 suffix left right (8 * k + 3) (by omega),
      byteAt_pad80 suffix left right (8 * k + 4) (by omega),
      byteAt_pad80 suffix left right (8 * k + 5) (by omega),
      byteAt_pad80 suffix left right (8 * k + 6) (by omega),
      byteAt_pad80 suffix left right (8 * k + 7) (by omega)]
  have hlt : ∀ j, j < 8 → ¬ (8 * k + j < 40) ∧ ¬ (8 * k + j < 80) ∧ 8 * k + j ≠ 80 ∧ 8 * k + j ≠ 135 := by
    intro j hj; omega
  have h0 := hlt 0 (by omega); have h1 := hlt 1 (by omega); have h2 := hlt 2 (by omega)
  have h3 := hlt 3 (by omega); have h4 := hlt 4 (by omega); have h5 := hlt 5 (by omega)
  have h6 := hlt 6 (by omega); have h7 := hlt 7 (by omega)
  simp only [Nat.add_zero] at h0
  simp only [h0.1, h0.2.1, h0.2.2.1, h0.2.2.2,
    h1.1, h1.2.1, h1.2.2.1, h1.2.2.2,
    h2.1, h2.2.1, h2.2.2.1, h2.2.2.2,
    h3.1, h3.2.1, h3.2.2.1, h3.2.2.2,
    h4.1, h4.2.1, h4.2.2.1, h4.2.2.2,
    h5.1, h5.2.1, h5.2.2.1, h5.2.2.2,
    h6.1, h6.2.1, h6.2.2.1, h6.2.2.2,
    h7.1, h7.2.1, h7.2.2.1, h7.2.2.2, ↓reduceDIte, ↓reduceIte]
  rfl

private theorem laneAt_pad80_16 (suffix : UInt8) (left right : Vector UInt8 40) :
    Internal.laneAt (padWith suffix RATE (⟨left.toArray⟩ ++ ⟨right.toArray⟩)) 128 =
      0x8000000000000000 := by
  unfold Internal.laneAt
  rw [byteAt_pad80 suffix left right 128 (by omega),
      byteAt_pad80 suffix left right 129 (by omega),
      byteAt_pad80 suffix left right 130 (by omega),
      byteAt_pad80 suffix left right 131 (by omega),
      byteAt_pad80 suffix left right 132 (by omega),
      byteAt_pad80 suffix left right 133 (by omega),
      byteAt_pad80 suffix left right 134 (by omega),
      byteAt_pad80 suffix left right 135 (by omega)]
  simp only [show ¬ (128 < 40) by decide, show ¬ (128 < 80) by decide, show 128 ≠ 80 by decide, show 128 ≠ 135 by decide,
    show ¬ (129 < 40) by decide, show ¬ (129 < 80) by decide, show 129 ≠ 80 by decide, show 129 ≠ 135 by decide,
    show ¬ (130 < 40) by decide, show ¬ (130 < 80) by decide, show 130 ≠ 80 by decide, show 130 ≠ 135 by decide,
    show ¬ (131 < 40) by decide, show ¬ (131 < 80) by decide, show 131 ≠ 80 by decide, show 131 ≠ 135 by decide,
    show ¬ (132 < 40) by decide, show ¬ (132 < 80) by decide, show 132 ≠ 80 by decide, show 132 ≠ 135 by decide,
    show ¬ (133 < 40) by decide, show ¬ (133 < 80) by decide, show 133 ≠ 80 by decide, show 133 ≠ 135 by decide,
    show ¬ (134 < 40) by decide, show ¬ (134 < 80) by decide, show 134 ≠ 80 by decide, show 134 ≠ 135 by decide,
    show ¬ (135 < 40) by decide, show ¬ (135 < 80) by decide, show 135 ≠ 80 by decide,
    ↓reduceDIte, ↓reduceIte]
  rfl

private theorem absorbBlock_pad80_eq (suffix : UInt8) (left right : Vector UInt8 40) :
    Internal.absorbBlock RATE State.zero
      (padWith suffix RATE (⟨left.toArray⟩ ++ ⟨right.toArray⟩)) 0 =
      compress80State suffix left right := by
  simp only [Internal.absorbBlock, Internal.blockLane, State.zero, compress80State, RATE,
    UInt64.zero_xor, Nat.zero_add]
  simp only [show (8 * 0 < 136) by decide, show (8 * 1 < 136) by decide,
    show (8 * 2 < 136) by decide, show (8 * 3 < 136) by decide,
    show (8 * 4 < 136) by decide, show (8 * 5 < 136) by decide,
    show (8 * 6 < 136) by decide, show (8 * 7 < 136) by decide,
    show (8 * 8 < 136) by decide, show (8 * 9 < 136) by decide,
    show (8 * 10 < 136) by decide, show (8 * 11 < 136) by decide,
    show (8 * 12 < 136) by decide, show (8 * 13 < 136) by decide,
    show (8 * 14 < 136) by decide, show (8 * 15 < 136) by decide,
    show (8 * 16 < 136) by decide, ↓reduceIte]
  have l0 := laneAt_pad80_left suffix left right ⟨0, by decide⟩
  have l1 := laneAt_pad80_left suffix left right ⟨1, by decide⟩
  have l2 := laneAt_pad80_left suffix left right ⟨2, by decide⟩
  have l3 := laneAt_pad80_left suffix left right ⟨3, by decide⟩
  have l4 := laneAt_pad80_left suffix left right ⟨4, by decide⟩
  have r0 := laneAt_pad80_right suffix left right ⟨0, by decide⟩
  have r1 := laneAt_pad80_right suffix left right ⟨1, by decide⟩
  have r2 := laneAt_pad80_right suffix left right ⟨2, by decide⟩
  have r3 := laneAt_pad80_right suffix left right ⟨3, by decide⟩
  have r4 := laneAt_pad80_right suffix left right ⟨4, by decide⟩
  have l10 := laneAt_pad80_10 suffix left right
  have l11 := laneAt_pad80_zero suffix left right 11 (by decide) (by decide)
  have l12 := laneAt_pad80_zero suffix left right 12 (by decide) (by decide)
  have l13 := laneAt_pad80_zero suffix left right 13 (by decide) (by decide)
  have l14 := laneAt_pad80_zero suffix left right 14 (by decide) (by decide)
  have l15 := laneAt_pad80_zero suffix left right 15 (by decide) (by decide)
  have l16 := laneAt_pad80_16 suffix left right
  simp only [RATE] at l0 l1 l2 l3 l4 r0 r1 r2 r3 r4 l10 l11 l12 l13 l14 l15 l16
  exact congrArg (fun x => x) (by congr 1 <;> first | exact l0 | exact l1 | exact l2 | exact l3 | exact l4 | exact r0 | exact r1 | exact r2 | exact r3 | exact r4 | exact l10 | exact l11 | exact l12 | exact l13 | exact l14 | exact l15 | exact l16)

/-- For any 80-byte input `left || right` and domain byte `suffix`, the single-permutation
compressor `compress80` equals the general sponge `keccakSponge320`. -/
theorem compress80_eq_sponge (suffix : UInt8) (left right : Vector UInt8 40) :
    compress80 suffix left right =
      keccakSponge320 suffix (⟨left.toArray⟩ ++ ⟨right.toArray⟩) := by
  have hsz : (ByteArray.mk left.toArray ++ ByteArray.mk right.toArray).size = 80 := by
    rw [ByteArray.size_append]; simp [ByteArray.size]
  unfold compress80 keccakSponge320 spongeAbsorbWith
  rw [hsz]
  change squeeze320 (keccakF (compress80State suffix left right)) =
    squeeze320 (Internal.absorbBlocks keccakF RATE
      (padWith suffix RATE (⟨left.toArray⟩ ++ ⟨right.toArray⟩)) 1 0 State.zero)
  simp only [Internal.absorbBlocks]
  rw [absorbBlock_pad80_eq]

/-! ## NIST FIPS 202 SHAKE256-320 Known-Answer Tests (Lean kernel verified) -/

theorem shake256_320_empty_kat :
    shake256_320Bytes ByteArray.empty =
      hexBytes "46b9dd2b0ba88d13233b3feb743eeb243fcd52ea62b81b82b50c27646ed5762fd75dc4ddd8c0f200" := by
  decide +kernel

theorem shake256_320_abc_kat :
    shake256_320Bytes (hexBytes "616263") =
      hexBytes "483366601360a8771c6863080cc4114d8db44530f8f1e1ee4f94ea37e78b5739d5a15bef186a5386" := by
  decide +kernel

theorem shake256_320_zeros80_kat :
    shake256_320Bytes ⟨Array.replicate 80 0⟩ =
      hexBytes "e23705e003f45d695b63c3e87ab8fdc8226b493e61c42df923cc0f03b553aaafeb3e73f6eebbc399" := by
  decide +kernel

theorem shake256_320_seq80_kat :
    shake256_320Bytes ⟨Array.ofFn (n := 80) fun i => UInt8.ofNat i.val⟩ =
      hexBytes "c2a11a26513bc86d6251bb14da1e7dd654e1072daa0bc8f06eadc4e6bf0d5a50ca54790545b0f2f9" := by
  decide +kernel

end EthLib.Cryptography.Hash.Keccak
