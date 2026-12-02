import SAV.BernsteinPolynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Convex.Deriv

open Polynomial

namespace SAV.RealBernstein

def shiftControls (controls : Nat → ℝ) : Nat → ℝ :=
  fun i => controls (i + 1)

def dropControls (controls : Nat → ℝ) : Nat → ℝ :=
  fun i => controls (i + 1) - controls i

def secondDropControls (controls : Nat → ℝ) : Nat → ℝ :=
  dropControls (dropControls controls)

noncomputable def sumNatRangePoly : Nat → (Nat → Polynomial ℝ) → Polynomial ℝ
  | 0, _ => 0
  | n + 1, f => sumNatRangePoly n f + f n

def sumNatRangeReal : Nat → (Nat → ℝ) → ℝ
  | 0, _ => 0
  | n + 1, f => sumNatRangeReal n f + f n

noncomputable def bernsteinBasisSum (n : Nat) (controls : Nat → ℝ) : Polynomial ℝ :=
  sumNatRangePoly (n + 1) fun i =>
    C (controls i * (SAV.BernsteinPolynomial.binomial n i : ℝ)) *
      X ^ i * (1 - X) ^ (n - i)

theorem sumNatRangePoly_add (n : Nat) (f g : Nat → Polynomial ℝ) :
    sumNatRangePoly n (fun i => f i + g i) =
      sumNatRangePoly n f + sumNatRangePoly n g := by
  induction n with
  | zero => simp [sumNatRangePoly]
  | succ n ih =>
      simp only [sumNatRangePoly]
      rw [ih]
      abel

theorem sumNatRangePoly_mul_left (n : Nat) (p : Polynomial ℝ)
    (f : Nat → Polynomial ℝ) :
    sumNatRangePoly n (fun i => p * f i) =
      p * sumNatRangePoly n f := by
  induction n with
  | zero => simp [sumNatRangePoly]
  | succ n ih =>
      simp only [sumNatRangePoly]
      rw [ih, left_distrib]

theorem sumNatRangePoly_congr {n : Nat} {f g : Nat → Polynomial ℝ}
    (hfg : ∀ i, i < n → f i = g i) :
    sumNatRangePoly n f = sumNatRangePoly n g := by
  induction n with
  | zero => simp [sumNatRangePoly]
  | succ n ih =>
      simp only [sumNatRangePoly]
      rw [ih (fun i hi => hfg i (by omega)), hfg n (by omega)]

theorem sumNatRangePoly_eval (n : Nat) (f : Nat → Polynomial ℝ) (x : ℝ) :
    (sumNatRangePoly n f).eval x =
      sumNatRangeReal n (fun i => (f i).eval x) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sumNatRangePoly, sumNatRangeReal, ih]

theorem sumNatRangeReal_mul_left (n : Nat) (c : ℝ) (f : Nat → ℝ) :
    sumNatRangeReal n (fun i => c * f i) =
      c * sumNatRangeReal n f := by
  induction n with
  | zero => simp [sumNatRangeReal]
  | succ n ih => simp [sumNatRangeReal, ih, left_distrib]

theorem sumNatRangeReal_congr {n : Nat} {f g : Nat → ℝ}
    (hfg : ∀ i, i < n → f i = g i) :
    sumNatRangeReal n f = sumNatRangeReal n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [sumNatRangeReal]
      rw [ih (fun i hi => hfg i (by omega)), hfg n (by omega)]

theorem sumNatRange_intCast (n : Nat) (f : Nat → Int) :
    (SAV.BernsteinPolynomial.sumNatRange n f : ℝ) =
      sumNatRangeReal n (fun i => (f i : ℝ)) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [SAV.BernsteinPolynomial.sumNatRange, sumNatRangeReal, ih]

theorem scaled_bernsteinBasisSum_term (n i : Nat) (hle : i ≤ n)
    (c Q t : Int) (hQ : (Q : ℝ) ≠ 0) :
    (Q : ℝ) ^ n * (c : ℝ) * (SAV.BernsteinPolynomial.binomial n i : ℝ) *
        ((t : ℝ) / (Q : ℝ)) ^ i *
        (1 - (t : ℝ) / (Q : ℝ)) ^ (n - i) =
      (c : ℝ) * (SAV.BernsteinPolynomial.binomial n i : ℝ) *
        (t : ℝ) ^ i * ((Q - t : Int) : ℝ) ^ (n - i) := by
  have hnormalized :
      1 - (t : ℝ) / (Q : ℝ) = ((Q - t : Int) : ℝ) / (Q : ℝ) := by
    rw [Int.cast_sub]
    field_simp
  rw [hnormalized, div_pow, div_pow]
  have hexp : i + (n - i) = n := Nat.add_sub_of_le hle
  field_simp [hQ]
  calc
    _ = ((c : ℝ) * (SAV.BernsteinPolynomial.binomial n i : ℝ) *
          (t : ℝ) ^ i * ((Q - t : Int) : ℝ) ^ (n - i)) *
        ((Q : ℝ) ^ i * (Q : ℝ) ^ (n - i)) := by
          rw [← pow_add, hexp]
          ring
    _ = _ := by ring

theorem sumNatRangePoly_succ_zero (n : Nat) (f : Nat → Polynomial ℝ)
    (hzero : f n = 0) :
    sumNatRangePoly (n + 1) f = sumNatRangePoly n f := by
  cases n with
  | zero => simp [sumNatRangePoly, hzero]
  | succ n => simp [sumNatRangePoly, hzero]

theorem sumNatRangePoly_split_first (n : Nat) (f : Nat → Polynomial ℝ) :
    sumNatRangePoly (n + 1) f =
      f 0 + sumNatRangePoly n (fun i => f (i + 1)) := by
  induction n with
  | zero => simp [sumNatRangePoly]
  | succ n ih =>
      simp only [sumNatRangePoly] at *
      rw [ih]
      abel

theorem bernsteinBasisSum_succ_tail_term (n i : Nat) (hle : i ≤ n)
    (c : ℝ) :
    C (c * (SAV.BernsteinPolynomial.binomial (n + 1) (i + 1) : ℝ)) *
        X ^ (i + 1) * (1 - X) ^ (n + 1 - (i + 1)) =
      (1 - X) *
          (C (c * (SAV.BernsteinPolynomial.binomial n (i + 1) : ℝ)) *
            X ^ (i + 1) * (1 - X) ^ (n - (i + 1))) +
        X * (C (c * (SAV.BernsteinPolynomial.binomial n i : ℝ)) *
          X ^ i * (1 - X) ^ (n - i)) := by
  have hbinom := SAV.BernsteinPolynomial.binomial_succ_right n i
  by_cases hlt : i < n
  · have hexp : n + 1 - (i + 1) = n - i := by omega
    have hstep : n - i = n - (i + 1) + 1 := by omega
    rw [hbinom, Nat.cast_add, hexp, hstep]
    rw [pow_succ X i, pow_succ (1 - X) (n - (i + 1))]
    simp only [map_add, map_mul, map_natCast]
    ring_nf
  · have heq : i = n := by omega
    subst i
    have hzero : SAV.BernsteinPolynomial.binomial n (n + 1) = 0 :=
      SAV.BernsteinPolynomial.binomial_eq_zero_of_lt (by omega)
    rw [hbinom, hzero, SAV.BernsteinPolynomial.binomial_self]
    simp only [Nat.cast_zero, Nat.cast_one, Nat.sub_self, pow_zero, map_zero,
      mul_zero, zero_mul]
    rw [pow_succ]
    ring_nf

theorem bernsteinBasisSum_succ (n : Nat) (controls : Nat → ℝ) :
    bernsteinBasisSum (n + 1) controls =
      (1 - X) * bernsteinBasisSum n controls +
        X * bernsteinBasisSum n (shiftControls controls) := by
  let base (i : Nat) :=
    C (controls i * (SAV.BernsteinPolynomial.binomial n i : ℝ)) *
      X ^ i * (1 - X) ^ (n - i)
  let shifted (i : Nat) :=
    C (controls (i + 1) *
      (SAV.BernsteinPolynomial.binomial n (i + 1) : ℝ)) *
      X ^ (i + 1) * (1 - X) ^ (n - (i + 1))
  let next (i : Nat) :=
    C (controls i *
      (SAV.BernsteinPolynomial.binomial (n + 1) i : ℝ)) *
      X ^ i * (1 - X) ^ (n + 1 - i)
  let shiftedControls (i : Nat) :=
    C (controls (i + 1) *
      (SAV.BernsteinPolynomial.binomial n i : ℝ)) *
      X ^ i * (1 - X) ^ (n - i)
  have hlast : shifted n = 0 := by
    have hb : SAV.BernsteinPolynomial.binomial n (n + 1) = 0 :=
      SAV.BernsteinPolynomial.binomial_eq_zero_of_lt (by omega)
    simp [shifted, hb]
  have hpad : sumNatRangePoly (n + 1) shifted =
      sumNatRangePoly n shifted :=
    sumNatRangePoly_succ_zero n shifted hlast
  have htail :
      sumNatRangePoly (n + 1) (fun i => next (i + 1)) =
        (1 - X) * sumNatRangePoly n shifted +
          X * sumNatRangePoly (n + 1) shiftedControls := by
    calc
      sumNatRangePoly (n + 1) (fun i => next (i + 1)) =
          sumNatRangePoly (n + 1) (fun i =>
            (1 - X) * shifted i + X * shiftedControls i) := by
              apply sumNatRangePoly_congr
              intro i hi
              exact bernsteinBasisSum_succ_tail_term n i (by omega)
                (controls (i + 1))
      _ = (1 - X) * sumNatRangePoly (n + 1) shifted +
            X * sumNatRangePoly (n + 1) shiftedControls := by
              rw [sumNatRangePoly_add, sumNatRangePoly_mul_left,
                sumNatRangePoly_mul_left]
      _ = (1 - X) * sumNatRangePoly n shifted +
            X * sumNatRangePoly (n + 1) shiftedControls := by rw [hpad]
  have hbase :
      bernsteinBasisSum n controls =
        base 0 + sumNatRangePoly n (fun i => base (i + 1)) := by
    rw [bernsteinBasisSum, sumNatRangePoly_split_first]
  have hshift :
      bernsteinBasisSum n (shiftControls controls) =
        sumNatRangePoly (n + 1) shiftedControls := by
    simp [bernsteinBasisSum, shiftedControls, sumNatRangePoly, shiftControls]
  have hsum : sumNatRangePoly n shifted =
      sumNatRangePoly n (fun i => base (i + 1)) := by
    rfl
  have hend : next 0 = (1 - X) * base 0 := by
    simp [next, base, SAV.BernsteinPolynomial.binomial_zero_right, pow_zero]
    ring
  calc
    bernsteinBasisSum (n + 1) controls =
        next 0 + sumNatRangePoly (n + 1) (fun i => next (i + 1)) := by
          unfold bernsteinBasisSum
          rw [sumNatRangePoly_split_first (n + 1)]
    _ = (1 - X) * bernsteinBasisSum n controls +
          X * bernsteinBasisSum n (shiftControls controls) := by
      rw [htail, hbase, hshift, hend, hsum]
      ring

noncomputable def controlPoly : Nat → (Nat → ℝ) → Polynomial ℝ
  | 0, controls => C (controls 0)
  | n + 1, controls =>
      (1 - X) * controlPoly n controls +
        X * controlPoly n (shiftControls controls)

theorem controlPoly_eq_bernsteinBasisSum (n : Nat) (controls : Nat → ℝ) :
    controlPoly n controls = bernsteinBasisSum n controls := by
  induction n generalizing controls with
  | zero =>
      simp [controlPoly, bernsteinBasisSum, sumNatRangePoly,
        SAV.BernsteinPolynomial.binomial]
  | succ n ih =>
      rw [controlPoly, bernsteinBasisSum_succ, ih controls,
        ih (shiftControls controls)]

theorem bernsteinBasisSum_eval_scaled_eq_bernsteinFunction
    (n : Nat) (controls : Nat → Int) (Q t : Int) (hQ : (Q : ℝ) ≠ 0) :
    (Q : ℝ) ^ n *
        (bernsteinBasisSum n (fun i => (controls i : ℝ))).eval
          ((t : ℝ) / (Q : ℝ)) =
      (SAV.BernsteinPolynomial.bernsteinFunction n controls Q t : ℝ) := by
  have hEval :
      (bernsteinBasisSum n (fun i => (controls i : ℝ))).eval
          ((t : ℝ) / (Q : ℝ)) =
        sumNatRangeReal (n + 1) (fun i =>
          (controls i : ℝ) * (SAV.BernsteinPolynomial.binomial n i : ℝ) *
            ((t : ℝ) / (Q : ℝ)) ^ i *
            (1 - (t : ℝ) / (Q : ℝ)) ^ (n - i)) := by
    simp [bernsteinBasisSum, sumNatRangePoly_eval]
  calc
    _ = (Q : ℝ) ^ n *
        sumNatRangeReal (n + 1) (fun i =>
          (controls i : ℝ) * (SAV.BernsteinPolynomial.binomial n i : ℝ) *
            ((t : ℝ) / (Q : ℝ)) ^ i *
            (1 - (t : ℝ) / (Q : ℝ)) ^ (n - i)) := by rw [hEval]
    _ = sumNatRangeReal (n + 1) (fun i =>
          (Q : ℝ) ^ n *
            ((controls i : ℝ) * (SAV.BernsteinPolynomial.binomial n i : ℝ) *
              ((t : ℝ) / (Q : ℝ)) ^ i *
              (1 - (t : ℝ) / (Q : ℝ)) ^ (n - i))) := by
          rw [← sumNatRangeReal_mul_left]
    _ = sumNatRangeReal (n + 1) (fun i =>
          ((controls i * (SAV.BernsteinPolynomial.binomial n i : Int) *
            t ^ i * (Q - t) ^ (n - i) : Int) : ℝ)) := by
          apply sumNatRangeReal_congr
          intro i hi
          calc
            _ = (Q : ℝ) ^ n * (controls i : ℝ) *
                (SAV.BernsteinPolynomial.binomial n i : ℝ) *
                ((t : ℝ) / (Q : ℝ)) ^ i *
                (1 - (t : ℝ) / (Q : ℝ)) ^ (n - i) := by ring
            _ = (controls i : ℝ) *
                (SAV.BernsteinPolynomial.binomial n i : ℝ) *
                (t : ℝ) ^ i * ((Q - t : Int) : ℝ) ^ (n - i) :=
              scaled_bernsteinBasisSum_term n i (by omega)
                (controls i) Q t hQ
            _ = ((controls i *
                (SAV.BernsteinPolynomial.binomial n i : Int) *
                t ^ i * (Q - t) ^ (n - i) : Int) : ℝ) := by
                  simp only [Int.cast_mul, Int.cast_pow, Int.cast_natCast]
    _ = (SAV.BernsteinPolynomial.bernsteinFunction n controls Q t : ℝ) := by
          rw [← sumNatRange_intCast]
          simp [SAV.BernsteinPolynomial.bernsteinFunction]

theorem controlPoly_eval_scaled_eq_bernsteinNumerator
    (n : Nat) (controls : List Int) (Q t : Int) (hQ : (Q : ℝ) ≠ 0) :
    (Q : ℝ) ^ n *
        (controlPoly n (fun i => (controls.getD i 0 : ℝ))).eval
          ((t : ℝ) / (Q : ℝ)) =
      (SAV.BernsteinPolynomial.bernsteinNumerator n controls Q t : ℝ) := by
  rw [controlPoly_eq_bernsteinBasisSum]
  rw [bernsteinBasisSum_eval_scaled_eq_bernsteinFunction n
    (fun i => controls.getD i 0) Q t hQ]
  rw [← SAV.BernsteinPolynomial.bernsteinNumerator_eq_function]

noncomputable def degreeFactor : Nat → Polynomial ℝ
  | 0 => 1
  | n + 1 => degreeFactor n + 1

theorem degreeFactor_eval (n : Nat) (x : ℝ) :
    (degreeFactor n).eval x = (n + 1 : ℝ) := by
  induction n with
  | zero => simp [degreeFactor]
  | succ n ih => simpa [degreeFactor] using congrArg (fun y : ℝ => y + 1) ih

theorem drop_shift_eq_shift_drop (controls : Nat → ℝ) :
    dropControls (shiftControls controls) =
      shiftControls (dropControls controls) := by
  funext i
  simp [dropControls, shiftControls, Nat.add_assoc]

theorem controlPoly_shift_sub (n : Nat) (controls : Nat → ℝ) :
    controlPoly n (shiftControls controls) - controlPoly n controls =
      controlPoly n (dropControls controls) := by
  induction n generalizing controls with
  | zero =>
      simp [controlPoly, shiftControls, dropControls]
  | succ n ih =>
      change
        ((1 - X) * controlPoly n (shiftControls controls) +
            X * controlPoly n (shiftControls (shiftControls controls))) -
          ((1 - X) * controlPoly n controls +
            X * controlPoly n (shiftControls controls)) =
          (1 - X) * controlPoly n (dropControls controls) +
            X * controlPoly n (shiftControls (dropControls controls))
      calc
        _ = (1 - X) *
              (controlPoly n (shiftControls controls) - controlPoly n controls) +
            X * (controlPoly n (shiftControls (shiftControls controls)) -
              controlPoly n (shiftControls controls)) := by ring
        _ = (1 - X) * controlPoly n (dropControls controls) +
            X * controlPoly n (shiftControls (dropControls controls)) := by
              rw [ih controls, ih (shiftControls controls), drop_shift_eq_shift_drop]

theorem derivative_controlPoly (n : Nat) (controls : Nat → ℝ) :
    derivative (controlPoly (n + 1) controls) =
      degreeFactor n * controlPoly n (dropControls controls) := by
  induction n generalizing controls with
  | zero =>
      simp [controlPoly, dropControls, shiftControls, degreeFactor,
        Polynomial.derivative_mul]
      ring
  | succ n ih =>
      have hshift := ih (shiftControls controls)
      have hdrop := controlPoly_shift_sub (n + 1) controls
      change derivative
          ((1 - X) * controlPoly (n + 1) controls +
            X * controlPoly (n + 1) (shiftControls controls)) =
        degreeFactor (n + 1) *
          ((1 - X) * controlPoly n (dropControls controls) +
            X * controlPoly n (shiftControls (dropControls controls)))
      simp only [Polynomial.derivative_add, Polynomial.derivative_mul,
        Polynomial.derivative_sub, Polynomial.derivative_X,
        Polynomial.derivative_one, one_mul, zero_sub]
      rw [ih controls, hshift, drop_shift_eq_shift_drop]
      calc
        _ = (controlPoly (n + 1) (shiftControls controls) -
            controlPoly (n + 1) controls) +
            degreeFactor n *
            ((1 - X) * controlPoly n (dropControls controls) +
            X * controlPoly n (shiftControls (dropControls controls))) := by
            ring_nf
        _ = degreeFactor (n + 1) *
            ((1 - X) * controlPoly n (dropControls controls) +
            X * controlPoly n (shiftControls (dropControls controls))) := by
            rw [hdrop]
            simp only [controlPoly, degreeFactor]
            ring

theorem derivative_degreeFactor (n : Nat) :
    derivative (degreeFactor n) = 0 := by
  induction n with
  | zero => simp [degreeFactor]
  | succ n ih => simp [degreeFactor, ih]

noncomputable def controlPolyEval (n : Nat) (controls : Nat → ℝ) : ℝ → ℝ :=
  fun x => (controlPoly n controls).eval x

theorem deriv_controlPolyEval (n : Nat) (controls : Nat → ℝ) (x : ℝ) :
    deriv (controlPolyEval n controls) x =
      (derivative (controlPoly n controls)).eval x := by
  exact (controlPoly n controls).hasDerivAt x |>.deriv

theorem secondDerivative_controlPoly (n : Nat) (controls : Nat → ℝ) :
    derivative (derivative (controlPoly (n + 2) controls)) =
      degreeFactor (n + 1) * degreeFactor n *
        controlPoly n (secondDropControls controls) := by
  rw [derivative_controlPoly (n + 1) controls]
  rw [Polynomial.derivative_mul, derivative_degreeFactor]
  simp only [zero_mul, zero_add]
  rw [derivative_controlPoly n (dropControls controls)]
  rw [← mul_assoc]
  rfl

theorem derivative_bernsteinBasisSum (n : Nat) (controls : Nat → ℝ) :
    derivative (bernsteinBasisSum (n + 1) controls) =
      degreeFactor n * bernsteinBasisSum n (dropControls controls) := by
  rw [← controlPoly_eq_bernsteinBasisSum (n + 1) controls]
  rw [derivative_controlPoly]
  rw [controlPoly_eq_bernsteinBasisSum]

theorem secondDerivative_bernsteinBasisSum (n : Nat) (controls : Nat → ℝ) :
    derivative (derivative (bernsteinBasisSum (n + 2) controls)) =
      degreeFactor (n + 1) * degreeFactor n *
        bernsteinBasisSum n (secondDropControls controls) := by
  rw [← controlPoly_eq_bernsteinBasisSum (n + 2) controls]
  rw [secondDerivative_controlPoly]
  rw [controlPoly_eq_bernsteinBasisSum]

theorem controlPoly_eval_nonneg (n : Nat) (controls : Nat → ℝ) (x : ℝ)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hcontrols : ∀ i, i ≤ n → 0 ≤ controls i) :
    0 ≤ (controlPoly n controls).eval x := by
  induction n generalizing controls with
  | zero =>
      simpa [controlPoly] using hcontrols 0 (by omega)
  | succ n ih =>
      have hleft := ih controls
        (fun i hi => hcontrols i (by omega))
      have hright := ih (shiftControls controls)
        (fun i hi => hcontrols (i + 1) (by omega))
      have hweight : 0 ≤ 1 - x := by linarith
      simp only [controlPoly, eval_add, eval_mul, eval_sub, eval_one, eval_X]
      exact add_nonneg (mul_nonneg hweight hleft) (mul_nonneg hx0 hright)

theorem controlPoly_neg (n : Nat) (controls : Nat → ℝ) :
    controlPoly n (fun i => -controls i) = -controlPoly n controls := by
  induction n generalizing controls with
  | zero => simp [controlPoly]
  | succ n ih =>
      change
        (1 - X) * controlPoly n (fun i => -controls i) +
            X * controlPoly n (fun i => -(shiftControls controls) i) =
          -((1 - X) * controlPoly n controls +
            X * controlPoly n (shiftControls controls))
      rw [ih controls, ih (shiftControls controls)]
      ring

theorem controlPoly_eval_nonpos (n : Nat) (controls : Nat → ℝ) (x : ℝ)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hcontrols : ∀ i, i ≤ n → controls i ≤ 0) :
    (controlPoly n controls).eval x ≤ 0 := by
  have hnonneg := controlPoly_eval_nonneg n (fun i => -controls i) x hx0 hx1
    (fun i hi => by linarith [hcontrols i hi])
  rw [controlPoly_neg] at hnonneg
  have hneg : 0 ≤ -(controlPoly n controls).eval x := by
    simpa using hnonneg
  linarith

theorem secondDerivative_eval_nonneg (n : Nat) (controls : Nat → ℝ) (x : ℝ)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hconvex : ∀ i, i ≤ n → 0 ≤ secondDropControls controls i) :
    0 ≤ (derivative (derivative (controlPoly (n + 2) controls))).eval x := by
  rw [secondDerivative_controlPoly]
  have hcurve := controlPoly_eval_nonneg n (secondDropControls controls) x hx0 hx1 hconvex
  have hfactor₁ : 0 ≤ (degreeFactor (n + 1)).eval x := by
    rw [degreeFactor_eval]
    positivity
  have hfactor₂ : 0 ≤ (degreeFactor n).eval x := by
    rw [degreeFactor_eval]
    positivity
  simp only [eval_mul]
  exact mul_nonneg (mul_nonneg hfactor₁ hfactor₂) hcurve

theorem deriv_controlPolyEval_nonpos (n : Nat) (controls : Nat → ℝ) (x : ℝ)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hdecreasing : ∀ i, i ≤ n → controls (i + 1) ≤ controls i) :
    deriv (controlPolyEval (n + 1) controls) x ≤ 0 := by
  rw [deriv_controlPolyEval, derivative_controlPoly]
  simp only [eval_mul]
  have hfactor : 0 ≤ (degreeFactor n).eval x := by
    rw [degreeFactor_eval]
    positivity
  have hcurve := controlPoly_eval_nonpos n (dropControls controls) x hx0 hx1
    (fun i hi => sub_nonpos.mpr (hdecreasing i hi))
  exact mul_nonpos_of_nonneg_of_nonpos hfactor hcurve

theorem iterated_deriv_two_controlPolyEval (n : Nat) (controls : Nat → ℝ) (x : ℝ) :
    deriv^[2] (controlPolyEval (n + 2) controls) x =
      (derivative (derivative (controlPoly (n + 2) controls))).eval x := by
  change deriv (deriv (controlPolyEval (n + 2) controls)) x = _
  have hderiv :
      deriv (controlPolyEval (n + 2) controls) =
        fun y => (derivative (controlPoly (n + 2) controls)).eval y := by
    funext y
    exact deriv_controlPolyEval (n + 2) controls y
  rw [hderiv]
  exact (derivative (controlPoly (n + 2) controls)).hasDerivAt x |>.deriv

theorem controlPolyEval_convexOn_of_secondDrops_nonneg
    (n : Nat) (controls : Nat → ℝ)
    (hconvex : ∀ i, i ≤ n → 0 ≤ secondDropControls controls i) :
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (controlPolyEval (n + 2) controls) := by
  apply convexOn_of_deriv2_nonneg (convex_Icc 0 1)
  · exact (controlPoly (n + 2) controls).differentiable.continuous.continuousOn
  · exact (controlPoly (n + 2) controls).differentiable.differentiableOn
  · have hderiv :
        deriv (controlPolyEval (n + 2) controls) =
          fun x => (derivative (controlPoly (n + 2) controls)).eval x := by
      funext x
      exact deriv_controlPolyEval (n + 2) controls x
    rw [hderiv]
    exact (derivative (controlPoly (n + 2) controls)).differentiable.differentiableOn
  · intro x hx
    rw [iterated_deriv_two_controlPolyEval]
    have hx' : x ∈ Set.Ioo (0 : ℝ) 1 := by
      simpa [interior_Icc] using hx
    exact secondDerivative_eval_nonneg n controls x
      (le_of_lt hx'.1) (le_of_lt hx'.2) hconvex

theorem controlPolyEval_antitoneOn_of_decreasing
    (n : Nat) (controls : Nat → ℝ)
    (hdecreasing : ∀ i, i ≤ n → controls (i + 1) ≤ controls i) :
    AntitoneOn (controlPolyEval (n + 1) controls) (Set.Icc (0 : ℝ) 1) := by
  apply antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
  · exact (controlPoly (n + 1) controls).differentiable.continuous.continuousOn
  · exact (controlPoly (n + 1) controls).differentiable.differentiableOn
  · intro x hx
    have hx' : x ∈ Set.Ioo (0 : ℝ) 1 := by
      simpa [interior_Icc] using hx
    exact deriv_controlPolyEval_nonpos n controls x
      (le_of_lt hx'.1) (le_of_lt hx'.2) hdecreasing

def listControlsReal (controls : List Int) : Nat → ℝ :=
  fun i => (controls.getD i 0 : ℝ)

theorem bernsteinList_antitoneOfStrictDrops (n : Nat) (controls : List Int)
    (hlen : controls.length = n + 2)
    (hdecreasing : ∀ i, i + 1 < controls.length →
      controls.getD (i + 1) 0 < controls.getD i 0) :
    AntitoneOn (controlPolyEval (n + 1) (listControlsReal controls))
      (Set.Icc (0 : ℝ) 1) := by
  apply controlPolyEval_antitoneOn_of_decreasing
  intro i hi
  have hindex : i + 1 < controls.length := by rw [hlen]; omega
  have hstrict := hdecreasing i hindex
  change (controls.getD (i + 1) 0 : ℝ) ≤ (controls.getD i 0 : ℝ)
  exact_mod_cast (le_of_lt hstrict)

theorem bernsteinList_convexOfNonincreasingDrops (n : Nat)
    (controls : List Int) (hlen : controls.length = n + 3)
    (hdrops : ∀ i, i + 2 < controls.length →
      controls.getD i 0 - controls.getD (i + 1) 0 ≥
        controls.getD (i + 1) 0 - controls.getD (i + 2) 0) :
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1)
      (controlPolyEval (n + 2) (listControlsReal controls)) := by
  apply controlPolyEval_convexOn_of_secondDrops_nonneg
  intro i hi
  have hindex : i + 2 < controls.length := by rw [hlen]; omega
  have hdrop := hdrops i hindex
  have hcurvature :
      0 ≤ controls.getD i 0 - 2 * controls.getD (i + 1) 0 +
        controls.getD (i + 2) 0 := by omega
  have hcurvatureReal :
      0 ≤ (controls.getD i 0 : ℝ) -
        2 * (controls.getD (i + 1) 0 : ℝ) +
        (controls.getD (i + 2) 0 : ℝ) := by
    exact_mod_cast hcurvature
  simp only [secondDropControls, dropControls, listControlsReal]
  nlinarith [hcurvatureReal]

theorem hasDerivAt_controlPoly (n : Nat) (controls : Nat → ℝ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => (controlPoly (n + 1) controls).eval y)
      ((n + 1 : ℝ) * (controlPoly n (dropControls controls)).eval x) x := by
  convert (controlPoly (n + 1) controls).hasDerivAt x using 1
  rw [derivative_controlPoly]
  simp [degreeFactor_eval]

end SAV.RealBernstein
