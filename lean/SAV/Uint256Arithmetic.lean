import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega

/-!
Mathematical specification for comparing two 512-bit products by their
base-2^256 high and low limbs. The Solidity assembly's limb extraction is
tested separately; this theorem proves the lexicographic comparison once the
limbs represent the products.
-/

namespace SAV.Uint256Arithmetic

def radix : Nat := 2 ^ 256

def limbs (n : Nat) : Nat × Nat :=
  (n / radix, n % radix)

def limbsGe (a b : Nat × Nat) : Prop :=
  b.1 < a.1 ∨ (a.1 = b.1 ∧ b.2 ≤ a.2)

theorem low_limb_lt_radix (n : Nat) : (limbs n).2 < radix :=
  Nat.mod_lt _ (by norm_num [radix])

theorem high_limb_lt_radix (n : Nat) (h : n < radix * radix) :
    (limbs n).1 < radix := by
  apply (Nat.div_lt_iff_lt_mul (by norm_num [radix])).2
  simpa [radix, Nat.mul_comm] using h

theorem limbs_recompose (n : Nat) :
    (limbs n).1 * radix + (limbs n).2 = n := by
  dsimp [limbs]
  simpa [Nat.mul_comm] using Nat.div_add_mod n radix

theorem limbsGe_iff (a b : Nat)
    (ha : a < radix * radix) (hb : b < radix * radix) :
    limbsGe (limbs a) (limbs b) ↔ b ≤ a := by
  have hla := low_limb_lt_radix a
  have hlb := low_limb_lt_radix b
  have hha := high_limb_lt_radix a ha
  have hhb := high_limb_lt_radix b hb
  have hra := limbs_recompose a
  have hrb := limbs_recompose b
  simp only [limbs, radix] at *
  constructor
  · intro h
    rcases h with hhi | ⟨heq, hlo⟩
    · omega
    · omega
  · intro hab
    by_cases hhi : (limbs b).1 < (limbs a).1
    · exact Or.inl hhi
    · right
      have hquot : (limbs b).1 ≤ (limbs a).1 :=
        Nat.div_le_div_right hab
      have heq : (limbs a).1 = (limbs b).1 := by omega
      have hlo : (limbs b).2 ≤ (limbs a).2 := by
        change b % radix ≤ a % radix
        have hdivEq : a / radix = b / radix := by
          simpa [limbs] using heq
        have hmulEq : b / radix * radix = a / radix * radix :=
          congrArg (fun q => q * radix) hdivEq.symm
        simp only [radix] at hmulEq
        rw [← hra, ← hrb] at hab
        rw [hmulEq] at hab
        have hab' : b / radix * radix + b % radix ≤
            b / radix * radix + a % radix := by
          simpa [radix] using hab
        exact (Nat.add_le_add_iff_left).mp hab'
      exact ⟨heq, hlo⟩

theorem product_limb_comparison (a b c d : Nat)
    (hab : a * b < radix * radix)
    (hcd : c * d < radix * radix) :
    limbsGe (limbs (a * b)) (limbs (c * d)) ↔ c * d ≤ a * b :=
  limbsGe_iff (a * b) (c * d) hab hcd

end SAV.Uint256Arithmetic
