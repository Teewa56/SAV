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
    (htarget : 0 < target) (hrate : rate < denominator) :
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

theorem net_grossForNet_eq_target (target rate denominator : Nat)
    (htarget : 0 < target) (hrate : rate < denominator) :
    net (grossForNet target rate denominator) rate denominator = target := by
  have hden : 0 < denominator := by omega
  let gross := grossForNet target rate denominator
  let retained := denominator - rate
  have hbounds := grossForNet_product_bounds target rate denominator htarget hrate
  have hlower : (target - 1) * denominator < gross * retained := by
    simpa [gross, retained] using hbounds.1
  have hupper : gross * retained ≤ target * denominator := by
    simpa [gross, retained] using hbounds.2
  have hgross_ge : target ≤ gross := by
    by_cases hge : target ≤ gross
    · exact hge
    · have hlt : gross < target := Nat.lt_of_not_ge hge
      have hmul1 : gross * retained ≤ gross * denominator :=
        Nat.mul_le_mul_left gross (Nat.sub_le _ _)
      have hmul2 : gross * denominator ≤ (target - 1) * denominator :=
        Nat.mul_le_mul_right denominator (by omega)
      omega
  have hdecomp : gross * retained + gross * rate = gross * denominator := by
    calc
      gross * retained + gross * rate = gross * (retained + rate) := by
        rw [Nat.mul_add]
      _ = gross * denominator := by
        rw [Nat.sub_add_cancel (Nat.le_of_lt hrate)]
  have htargetParts : (gross - target) * denominator +
      target * denominator = gross * denominator := by
    calc
      (gross - target) * denominator + target * denominator =
          ((gross - target) + target) * denominator := by rw [Nat.add_mul]
      _ = gross * denominator := by
        rw [Nat.sub_add_cancel hgross_ge]
  have hfeeLowerProduct : (gross - target) * denominator ≤ gross * rate := by
    omega
  have hfeeUpperProduct :
      gross * rate < (gross - target) * denominator + denominator := by
    have htargetSplit : (target - 1) * denominator + denominator =
        target * denominator := by
      calc
        (target - 1) * denominator + denominator =
            (target - 1) * denominator + 1 * denominator := by simp
        _ = ((target - 1) + 1) * denominator := by rw [← Nat.add_mul]
        _ = target * denominator := by
          rw [Nat.sub_add_cancel (by omega : 1 ≤ target)]
    have hsum : (gross - target) * denominator +
        ((target - 1) * denominator + denominator) =
        gross * denominator := by
      calc
        (gross - target) * denominator +
            ((target - 1) * denominator + denominator) =
            (gross - target) * denominator + target * denominator := by
              rw [htargetSplit]
        _ = gross * denominator := htargetParts
    omega
  have hfeeLower :
      gross - target ≤ gross * rate / denominator :=
    (Nat.le_div_iff_mul_le hden).2 hfeeLowerProduct
  have hfeeUpper :
      gross * rate / denominator ≤ gross - target := by
    apply (Nat.div_le_iff_le_mul hden).2
    omega
  have hfee : fee gross rate denominator = gross - target := by
    unfold fee
    omega
  change gross - fee gross rate denominator = target
  rw [hfee]
  omega

theorem grossForNet_le_of_net_ge (target rate denominator gross : Nat)
    (htarget : 0 < target) (hrate : rate < denominator)
    (hnet : target ≤ net gross rate denominator) :
    grossForNet target rate denominator ≤ gross := by
  have hden : 0 < denominator := by omega
  let retained := denominator - rate
  have hgross_ge : target ≤ gross := by
    have hnetle := net_le_gross gross rate denominator hden hrate
    omega
  have hfee : fee gross rate denominator ≤ gross - target := by
    unfold net at hnet
    omega
  have hfeeProduct :
      gross * rate ≤ (gross - target) * denominator + denominator - 1 := by
    apply (Nat.div_le_iff_le_mul hden).1
    exact hfee
  have hdecomp : gross * retained + gross * rate = gross * denominator := by
    calc
      gross * retained + gross * rate = gross * (retained + rate) := by
        rw [Nat.mul_add]
      _ = gross * denominator := by
        rw [Nat.sub_add_cancel (Nat.le_of_lt hrate)]
  have htargetParts : (gross - target) * denominator +
      target * denominator = gross * denominator := by
    calc
      (gross - target) * denominator + target * denominator =
          ((gross - target) + target) * denominator := by rw [Nat.add_mul]
      _ = gross * denominator := by
        rw [Nat.sub_add_cancel hgross_ge]
  have htargetSplit : (target - 1) * denominator + denominator =
      target * denominator := by
    calc
      (target - 1) * denominator + denominator =
          (target - 1) * denominator + 1 * denominator := by simp
      _ = ((target - 1) + 1) * denominator := by rw [← Nat.add_mul]
      _ = target * denominator := by
        rw [Nat.sub_add_cancel (by omega : 1 ≤ target)]
  have hsum : (gross - target) * denominator +
      ((target - 1) * denominator + denominator) =
      gross * denominator := by
    calc
      (gross - target) * denominator +
          ((target - 1) * denominator + denominator) =
          (gross - target) * denominator + target * denominator := by
            rw [htargetSplit]
      _ = gross * denominator := htargetParts
  have hproductLower : (target - 1) * denominator < gross * retained := by
    omega
  have hquotient : (target - 1) * denominator / retained < gross :=
    (Nat.div_lt_iff_lt_mul (by omega)).2 hproductLower
  have hgrossFormula :
      grossForNet target rate denominator =
        (target - 1) * denominator / retained + 1 := by
    simp [grossForNet, Nat.ne_of_gt htarget, retained]
  rw [hgrossFormula]
  omega

end SAV.FeeSoundness
