module

public import EthLib.Cryptography.Proofs.Merkle.RandomOracle.Collision

/-!
# 320-Bit (40-Byte) Classical Random-Oracle Collision Bound

Instantiates EthLib's generic classical random-oracle collision theorem
(`prEvent_collision_le`) at digest width `Hash40 := Vector UInt8 40`
(`Nat.card Hash40 = 2^320`), giving the explicit `q * (q / 2^320)` upper bound
for `q` adaptive oracle queries (160-bit classical birthday security target).
-/

@[expose] public section

set_option exponentiation.threshold 512
namespace EthLib.Cryptography.Merkle.RandomOracle

open OracleComp OracleSpec ENNReal

/-- A 40-byte (320-bit) hash digest. -/
abbrev Hash40 : Type := Vector UInt8 40

/-- Equivalence between a 40-byte vector and a function `Fin 40 → UInt8`. -/
def hash40Equiv : Hash40 ≃ (Fin 40 → UInt8) where
  toFun v i := v[i]
  invFun f := Vector.ofFn f
  left_inv v := by
    apply Vector.ext
    intro i hi
    simp
  right_inv f := by
    funext i
    simp

/-- Exact cardinality of the 40-byte digest space: `2^320`. -/
theorem card_Hash40 : Nat.card Hash40 = 2 ^ 320 := by
  have hu8 : Nat.card UInt8 = 256 := by
    have e : UInt8 ≃ Fin 256 :=
      { toFun := fun b => ⟨b.toNat, b.toBitVec.isLt⟩
        invFun := fun i => UInt8.ofNat i.val
        left_inv := fun b => by
          apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
          change b.toNat % 256 = b.toNat
          exact Nat.mod_eq_of_lt b.toBitVec.isLt
        right_inv := fun i => by
          apply Fin.ext
          change i.val % 256 = i.val
          exact Nat.mod_eq_of_lt i.isLt }
    rw [Nat.card_congr e, Nat.card_fin]
  rw [Nat.card_congr hash40Equiv, Nat.card_fun, hu8, Nat.card_fin]
  rw [show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_mul]

/-- Any `q`-query adaptive classical adversary against a 40-byte (320-bit) random oracle
finds a collision with probability at most `q * (q / 2^320)`. -/
theorem prEvent_collision_le_40 {D α : Type} [DecidableEq D] [SampleableType Hash40]
    (oa : OracleComp (unifSpec + (D →ₒ Hash40)) α) {q : Nat}
    (hq : IsQueryBoundP oa (fun t => t.isRight = true) q) :
    Pr{let z ← (simulateQ (D →ₒ Hash40).romImpl oa).run ∅}[Collision z.2] ≤
      q * ((q : ℝ≥0∞) / (2 ^ 320 : Nat)) := by
  have h := prEvent_collision_le (D := D) (R := Hash40) oa hq
  rw [card_Hash40] at h
  exact h

end EthLib.Cryptography.Merkle.RandomOracle
