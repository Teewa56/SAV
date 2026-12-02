/-!
Natural-number specification of the fee formulas in `SAVFee`.

This proves the arithmetic properties of the intended `mulDiv` results. It
does not verify the Solidity 512-bit implementation of `_mulDiv`.
-/

namespace SAV.FeeSoundness

def fee (gross rate denominator : Nat) : Nat :=
  gross * rate / denominator

def net (gross rate denominator : Nat) : Nat :=
  gross - fee gross rate denominator

def grossForNet (target rate denominator : Nat) : Nat :=
  if target = 0 then 0
  else (target - 1) * denominator / (denominator - rate) + 1

theorem fee_le_gross (gross rate denominator : Nat)
    (hden : 0 < denominator) (hrate : rate < denominator) :
    fee gross rate denominator ≤ gross := by
  unfold fee
  apply (Nat.div_le_iff_le_mul hden).2
  have hmul : gross * rate ≤ gross * denominator :=
    Nat.mul_le_mul_left gross (Nat.le_of_lt hrate)
  omega

theorem net_le_gross (gross rate denominator : Nat)
    (hden : 0 < denominator) (hrate : rate < denominator) :
    net gross rate denominator ≤ gross := by
  have hfee := fee_le_gross gross rate denominator hden hrate
  unfold net
  omega

theorem net_add_fee_eq_gross (gross rate denominator : Nat)
    (hden : 0 < denominator) (hrate : rate < denominator) :
    net gross rate denominator + fee gross rate denominator = gross := by
  have hfee := fee_le_gross gross rate denominator hden hrate
  unfold net
  omega

theorem grossForNet_zero (rate denominator : Nat) :
    grossForNet 0 rate denominator = 0 := by
  simp [grossForNet]

theorem grossForNet_positive (target rate denominator : Nat)
    (htarget : 0 < target) :
    0 < grossForNet target rate denominator := by
  simp [grossForNet, Nat.ne_of_gt htarget]

theorem grossForNet_product_bounds (target rate denominator : Nat)
    (htarget : 0 < target) (hden : 0 < denominator)
    (hrate : rate < denominator) :
    (target - 1) * denominator <
        grossForNet target rate denominator * (denominator - rate) ∧
      grossForNet target rate denominator * (denominator - rate) ≤
        target * denominator := by
  have hc : 0 < denominator - rate := by omega
  have hcle : denominator - rate ≤ denominator := Nat.sub_le _ _
  let base := (target - 1) * denominator
  let width := denominator - rate
  let quotient := base / width
  let remainder := base % width
  have hdiv := Nat.div_add_mod base width
  have hmod : remainder < width := Nat.mod_lt base hc
  have htarget' : target - 1 + 1 = target := by omega
  have hdiv' : quotient * width + remainder = base := by
    calc
      quotient * width + remainder = width * quotient + remainder := by
        rw [Nat.mul_comm]
      _ = base := hdiv
  have hbase : base + denominator = target * denominator := by
    dsimp [base]
    calc
      (target - 1) * denominator + denominator =
          (target - 1) * denominator + 1 * denominator := by simp
      _ = ((target - 1) + 1) * denominator := by rw [← Nat.add_mul]
      _ = target * denominator := by rw [htarget']
  constructor
  · have hgross : grossForNet target rate denominator = quotient + 1 := by
      simp [grossForNet, Nat.ne_of_gt htarget, quotient, base, width]
    rw [hgross, Nat.add_mul, Nat.one_mul]
    change base < quotient * width + width
    omega
  · have hgross : grossForNet target rate denominator = quotient + 1 := by
      simp [grossForNet, Nat.ne_of_gt htarget, quotient, base, width]
    rw [hgross, Nat.add_mul, Nat.one_mul]
    change quotient * width + width ≤ target * denominator
    omega

end SAV.FeeSoundness
