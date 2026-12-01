import SAV.ConcreteBlend

/-!
The upward-rounded blend uses `ceilDiv` at every de Casteljau layer. This
lemma isolates the integer rounding fact needed to bound the error contributed
by one such division.
-/

namespace SAV.ConcreteBlend

theorem ceilDiv_residual {n Q : Int} (hQ : 0 < Q) :
    0 ≤ Q * ceilDiv n Q - n ∧ Q * ceilDiv n Q - n < Q := by
  let q : Int := (-n) / Q
  have hqmul : q * Q ≤ -n := by
    exact Int.ediv_mul_le (-n) (by omega)
  have hqnext : -n < q * Q + Q := by
    have hdiv : (-n) / Q ≤ q := by omega
    exact (Int.ediv_le_iff_le_mul hQ).mp hdiv
  have hlow : n ≤ Q * (-q) := by
    have hneg := Int.neg_le_neg hqmul
    simpa [Int.mul_neg, Int.mul_comm] using hneg
  have hhigh : Q * (-q) < n + Q := by
    have hmulneg : Q * (-q) = -(q * Q) := by
      simp [Int.mul_neg, Int.mul_comm]
    rw [hmulneg]
    omega
  change 0 ≤ Q * (-q) - n ∧ Q * (-q) - n < Q
  constructor <;> omega

end SAV.ConcreteBlend
