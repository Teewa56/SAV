import SAV.DerivativeIdentity

/-!
The real-parameter Bernstein polynomial written with integer coefficients
and an integer parameter numerator. This file deliberately uses only Lean's
core list and integer library; `binomial` supplies the Pascal recurrence
normally provided by a combinatorics package.

The sum and derivative formulas are defined for every degree. The sum is
proved equal to a function-indexed de Casteljau evaluator at every degree and
row index, and its endpoint evaluations are also proved in arbitrary degree.
The direct connection from the list-based `exactLayers` implementation is
currently proved only through degree two. The derivative bridges are still
base cases. The dual tangent uses the parameter numerator `t`, so it
represents `Q` times the ordinary derivative with respect to `t`.
-/

namespace SAV.BernsteinPolynomial

open SAV.ShapeBounds
open SAV.DerivativeIdentity
open SAV.ConcreteBlend

def binomial : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | n + 1, k + 1 => binomial n k + binomial n (k + 1)

def sumNatRange : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumNatRange n f + f n

def bernsteinFunction (n : Nat) (controls : Nat → Int) (Q t : Int) : Int :=
  sumNatRange (n + 1) fun i =>
    controls i * (binomial n i : Int) * t ^ i * (Q - t) ^ (n - i)

theorem binomial_succ_right (n i : Nat) :
    binomial (n + 1) (i + 1) = binomial n i + binomial n (i + 1) := by
  rfl

theorem binomial_succ_zero (n : Nat) :
    binomial (n + 1) 0 = 1 := by
  rfl

theorem binomial_zero_right (n : Nat) : binomial n 0 = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rfl

theorem binomial_eq_zero_of_lt {n k : Nat} (h : n < k) : binomial n k = 0 := by
  induction n generalizing k with
  | zero =>
      cases k with
      | zero => omega
      | succ k => rfl
  | succ n ih =>
      cases k with
      | zero => omega
      | succ k =>
          simp only [binomial]
          rw [ih (by omega), ih (by omega)]

theorem binomial_self (n : Nat) : binomial n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [binomial]
      rw [ih, binomial_eq_zero_of_lt (by omega)]

theorem bernstein_succ_tail_term (n i : Nat) (hle : i ≤ n) (c Q t : Int) :
    c * (binomial (n + 1) (i + 1) : Int) *
        t ^ (i + 1) * (Q - t) ^ (n + 1 - (i + 1)) =
      (Q - t) *
          (c * (binomial n (i + 1) : Int) *
            t ^ (i + 1) * (Q - t) ^ (n - (i + 1))) +
        t * (c * (binomial n i : Int) *
          t ^ i * (Q - t) ^ (n - i)) := by
  have hbinom := binomial_succ_right n i
  by_cases hlt : i < n
  · have hexp : n + 1 - (i + 1) = n - i := by omega
    have hstep : n - i = n - (i + 1) + 1 := by omega
    calc
      c * ↑(binomial (n + 1) (i + 1)) *
          t ^ (i + 1) * (Q - t) ^ (n + 1 - (i + 1)) =
        (c * ↑(binomial n i) + c * ↑(binomial n (i + 1))) *
          (t ^ i * t) * ((Q - t) ^ (n - (i + 1)) * (Q - t)) := by
            rw [hbinom, Int.natCast_add, hexp, hstep]
            rw [Int.pow_succ t i, Int.pow_succ (Q - t) (n - (i + 1))]
            rw [Int.mul_add]
      _ = ((c * ↑(binomial n i)) * (t ^ i * t) +
          (c * ↑(binomial n (i + 1))) * (t ^ i * t)) *
          ((Q - t) ^ (n - (i + 1)) * (Q - t)) := by rw [Int.add_mul]
      _ = ((c * ↑(binomial n i)) * (t ^ i * t)) *
          ((Q - t) ^ (n - (i + 1)) * (Q - t)) +
          ((c * ↑(binomial n (i + 1))) * (t ^ i * t)) *
          ((Q - t) ^ (n - (i + 1)) * (Q - t)) := by rw [Int.add_mul]
      _ = (Q - t) *
            (c * ↑(binomial n (i + 1)) * (t ^ i * t) *
              (Q - t) ^ (n - (i + 1))) +
          t * (c * ↑(binomial n i) * t ^ i *
            ((Q - t) ^ (n - (i + 1)) * (Q - t))) := by ac_rfl
      _ = (Q - t) *
            (c * ↑(binomial n (i + 1)) * t ^ (i + 1) *
              (Q - t) ^ (n - (i + 1))) +
          t * (c * ↑(binomial n i) * t ^ i * (Q - t) ^ (n - i)) := by
            rw [← Int.pow_succ t i, hstep]
            rw [← Int.pow_succ (Q - t) (n - (i + 1))]
  · have heq : i = n := by omega
    subst i
    have hzero : binomial n (n + 1) = 0 :=
      binomial_eq_zero_of_lt (by omega)
    rw [hbinom, hzero, binomial_self]
    simp [Int.pow_succ, Nat.sub_self]
    ac_rfl

theorem sumNatRange_add (n : Nat) (f g : Nat → Int) :
    sumNatRange n (fun i => f i + g i) =
      sumNatRange n f + sumNatRange n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [sumNatRange]
      rw [ih]
      omega

theorem sumNatRange_mul_left (n : Nat) (k : Int) (f : Nat → Int) :
    sumNatRange n (fun i => k * f i) = k * sumNatRange n f := by
  induction n with
  | zero => simp [sumNatRange]
  | succ n ih =>
      simp only [sumNatRange]
      rw [ih, Int.mul_add]

theorem sumNatRange_split_first (n : Nat) (f : Nat → Int) :
    sumNatRange (n + 1) f =
      f 0 + sumNatRange n (fun i => f (i + 1)) := by
  induction n with
  | zero => simp [sumNatRange]
  | succ n ih =>
      change sumNatRange (n + 1) f + f (n + 1) =
        f 0 + (sumNatRange n (fun i => f (i + 1)) + f (n + 1))
      rw [ih]
      omega

theorem sumNatRange_succ_zero (n : Nat) (f : Nat → Int) (hzero : f n = 0) :
    sumNatRange (n + 1) f = sumNatRange n f := by
  cases n with
  | zero => simp [sumNatRange, hzero]
  | succ n => simp [sumNatRange, hzero]

theorem sumNatRange_congr {n : Nat} {f g : Nat → Int}
    (hfg : ∀ i, i < n → f i = g i) :
    sumNatRange n f = sumNatRange n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [sumNatRange]
      rw [ih (fun i hi => hfg i (by omega)), hfg n (by omega)]

theorem sumNatRange_split_succ (n : Nat) (f : Nat → Int) :
    sumNatRange (n + 2) f =
      f 0 + sumNatRange (n + 1) (fun i => f (i + 1)) := by
  induction n with
  | zero => simp [sumNatRange]
  | succ n ih =>
      change sumNatRange (n + 2) f + f (n + 2) =
        f 0 + (sumNatRange (n + 1) (fun i => f (i + 1)) + f (n + 2))
      rw [ih]
      omega

theorem sumNatRange_eq_first {n : Nat} {f : Nat → Int}
    (hzero : ∀ i, 0 < i → f i = 0) :
    sumNatRange (n + 1) f = f 0 := by
  induction n with
  | zero => simp [sumNatRange]
  | succ n ih =>
      change sumNatRange (n + 1) f + f (n + 1) = f 0
      rw [ih, hzero (n + 1) (by omega), Int.add_zero]

theorem sumNatRange_eq_last {n : Nat} {f : Nat → Int}
    (hzero : ∀ i, i < n → f i = 0) :
    sumNatRange (n + 1) f = f n := by
  induction n with
  | zero => simp [sumNatRange]
  | succ n ih =>
      change sumNatRange (n + 1) f + f (n + 1) = f (n + 1)
      rw [ih (fun i hi => hzero i (by omega)), hzero n (by omega)]
      simp

theorem bernsteinFunction_succ (n : Nat) (controls : Nat → Int) (Q t : Int) :
    bernsteinFunction (n + 1) controls Q t =
      (Q - t) * bernsteinFunction n controls Q t +
        t * bernsteinFunction n (fun i => controls (i + 1)) Q t := by
  let base (i : Nat) :=
    controls i * (binomial n i : Int) * t ^ i * (Q - t) ^ (n - i)
  let shifted (i : Nat) :=
    controls (i + 1) * (binomial n (i + 1) : Int) *
      t ^ (i + 1) * (Q - t) ^ (n - (i + 1))
  let next (i : Nat) :=
    controls i * (binomial (n + 1) i : Int) *
      t ^ i * (Q - t) ^ (n + 1 - i)
  let shiftedControls (i : Nat) :=
    controls (i + 1) * (binomial n i : Int) * t ^ i * (Q - t) ^ (n - i)
  have hlast : shifted n = 0 := by
    have hb : binomial n (n + 1) = 0 :=
      binomial_eq_zero_of_lt (by omega)
    simp [shifted, hb]
  have hpad : sumNatRange (n + 1) shifted = sumNatRange n shifted :=
    sumNatRange_succ_zero n shifted hlast
  have htail :
      sumNatRange (n + 1) (fun i => next (i + 1)) =
        (Q - t) * sumNatRange n shifted +
          t * sumNatRange (n + 1) shiftedControls := by
    calc
      sumNatRange (n + 1) (fun i => next (i + 1)) =
          sumNatRange (n + 1) (fun i =>
            (Q - t) * shifted i + t * shiftedControls i) := by
              apply sumNatRange_congr
              intro i hi
              exact bernstein_succ_tail_term n i (by omega)
                (controls (i + 1)) Q t
      _ = (Q - t) * sumNatRange (n + 1) shifted +
            t * sumNatRange (n + 1) shiftedControls := by
              rw [sumNatRange_add, sumNatRange_mul_left, sumNatRange_mul_left]
      _ = (Q - t) * sumNatRange n shifted +
            t * sumNatRange (n + 1) shiftedControls := by rw [hpad]
  have hbase :
      bernsteinFunction n controls Q t =
        base 0 + sumNatRange n (fun i => base (i + 1)) := by
    simpa [bernsteinFunction, base] using
      (sumNatRange_split_first n (fun i =>
        controls i * (binomial n i : Int) * t ^ i * (Q - t) ^ (n - i)))
  have hshift :
      bernsteinFunction n (fun i => controls (i + 1)) Q t =
        sumNatRange (n + 1) shiftedControls := by
    simp [bernsteinFunction, shiftedControls, sumNatRange]
  have hsum : sumNatRange n shifted =
      sumNatRange n (fun i => base (i + 1)) := by
    rfl
  have hend : next 0 = (Q - t) * base 0 := by
    simp [next, base, binomial_zero_right, Int.pow_succ]
    ac_rfl
  calc
    bernsteinFunction (n + 1) controls Q t =
        next 0 + sumNatRange (n + 1) (fun i => next (i + 1)) := by
          unfold bernsteinFunction
          rw [sumNatRange_split_first (n + 1)]
    _ = (Q - t) * bernsteinFunction n controls Q t +
          t * bernsteinFunction n (fun i => controls (i + 1)) Q t := by
      rw [htail, hbase, hshift, hend]
      rw [hsum]
      simp [Int.mul_add, Int.add_comm, Int.add_left_comm]

theorem bernsteinFunction_succ_is_deCasteljau (n : Nat)
    (controls : Nat → Int) (Q t : Int) :
    bernsteinFunction (n + 1) controls Q t =
      weighted Q t
        (bernsteinFunction n controls Q t)
        (bernsteinFunction n (fun i => controls (i + 1)) Q t) := by
  rw [bernsteinFunction_succ]
  rfl

def deCasteljauFunction (Q t : Int) : Nat → (Nat → Int) → Nat → Int
  | 0, controls, i => controls i
  | n + 1, controls, i =>
      weighted Q t
        (deCasteljauFunction Q t n controls i)
        (deCasteljauFunction Q t n controls (i + 1))

theorem deCasteljauFunction_eq_bernsteinFunction (Q t : Int) :
    ∀ n controls i,
      deCasteljauFunction Q t n controls i =
        bernsteinFunction n (fun j => controls (i + j)) Q t := by
  intro n
  induction n with
  | zero =>
      intro controls i
      simp [deCasteljauFunction, bernsteinFunction, sumNatRange, binomial]
  | succ n ih =>
      intro controls i
      rw [deCasteljauFunction, bernsteinFunction_succ]
      rw [ih controls i, ih controls (i + 1)]
      congr 2
      funext j
      congr 1
      omega

def bernsteinNumerator (n : Nat) (controls : List Int) (Q t : Int) : Int :=
  sumNatRange (n + 1) fun i =>
    (controls.getD i 0) * (binomial n i : Int) * t ^ i * (Q - t) ^ (n - i)

theorem bernsteinNumerator_eq_function (n : Nat) (controls : List Int) (Q t : Int) :
    bernsteinNumerator n controls Q t =
      bernsteinFunction n (fun i => controls.getD i 0) Q t := by
  rfl

/-- The Bernstein adjacent-difference candidate for the derivative numerator. -/
def bernsteinDerivativeNumerator (n : Nat) (controls : List Int) (Q t : Int) : Int :=
  if n = 0 then 0 else
    (n : Int) * sumNatRange n (fun i =>
      ((controls.getD (i + 1) 0) - controls.getD i 0) *
        (binomial (n - 1) i : Int) * t ^ i * (Q - t) ^ (n - 1 - i))

def bernsteinSecondDerivativeNumerator
    (n : Nat) (controls : List Int) (Q t : Int) : Int :=
  if n < 2 then 0 else
    (n : Int) * ((n - 1 : Nat) : Int) *
      sumNatRange (n - 1) (fun i =>
        ((secondDifferences controls).getD i 0) *
          (binomial (n - 2) i : Int) * t ^ i * (Q - t) ^ (n - 2 - i))

theorem bernsteinNumerator_at_zero (n : Nat) (controls : List Int) (Q : Int) :
    bernsteinNumerator n controls Q 0 = (controls.getD 0 0) * Q ^ n := by
  unfold bernsteinNumerator
  rw [sumNatRange_eq_first]
  · simp [binomial_zero_right]
  · intro i hi
    simp [Int.zero_pow, Nat.ne_of_gt hi]

theorem bernsteinNumerator_at_endpoint (n : Nat) (controls : List Int) (Q : Int) :
    bernsteinNumerator n controls Q Q =
      (controls.getD n 0) * Q ^ n := by
  unfold bernsteinNumerator
  rw [sumNatRange_eq_last]
  · simp [binomial_self]
  · intro i hi
    have hpow : 0 < n - i := by omega
    simp [Int.zero_pow, Nat.ne_of_gt hpow]

theorem bernsteinNumerator_degree_zero (c Q t : Int) :
    bernsteinNumerator 0 [c] Q t = c := by
  simp [bernsteinNumerator, sumNatRange, binomial]

theorem bernsteinNumerator_degree_one (a b Q t : Int) :
    bernsteinNumerator 1 [a, b] Q t = (Q - t) * a + t * b := by
  simp [bernsteinNumerator, sumNatRange, binomial, Int.pow_one, Int.mul_comm]

theorem bernsteinDerivativeNumerator_degree_one (a b Q t : Int) :
    bernsteinDerivativeNumerator 1 [a, b] Q t = b - a := by
  simp [bernsteinDerivativeNumerator, sumNatRange, binomial]

theorem exactLayer_degree_one_is_bernstein (a b Q t : Int) :
    exactLayer Q t [a, b] = [bernsteinNumerator 1 [a, b] Q t] := by
  simp [exactLayer, weighted, bernsteinNumerator_degree_one]

theorem bernsteinDerivativeNumerator_degree_two (a b c Q t : Int) :
    bernsteinDerivativeNumerator 2 [a, b, c] Q t =
      -(2 * weighted Q t (a - b) (b - c)) := by
  have hba : b - a = -(a - b) := by omega
  have hcb : c - b = -(b - c) := by omega
  calc
    bernsteinDerivativeNumerator 2 [a, b, c] Q t =
        2 * weighted Q t (b - a) (c - b) := by
      simp [bernsteinDerivativeNumerator, sumNatRange, binomial,
        weighted, Int.pow_one, Int.mul_comm]
    _ = 2 * weighted Q t (-(a - b)) (-(b - c)) := by rw [hba, hcb]
    _ = -(2 * weighted Q t (a - b) (b - c)) := by
      simp only [weighted, Int.mul_neg]
      rw [← Int.neg_add]
      simp only [Int.mul_neg]

theorem bernsteinSecondDerivativeNumerator_degree_two (a b c Q t : Int) :
    bernsteinSecondDerivativeNumerator 2 [a, b, c] Q t =
      2 * (a - 2 * b + c) := by
  simp [bernsteinSecondDerivativeNumerator, sumNatRange, secondDifferences,
    adjacentDrops, binomial] <;> omega

theorem exactLayers_degree_two_is_bernstein (a b c Q t : Int) :
    exactLayers Q t 2 [a, b, c] = [bernsteinNumerator 2 [a, b, c] Q t] := by
  simp only [exactLayers, exactLayer, weighted]
  simp [bernsteinNumerator, sumNatRange, binomial,
    Int.pow_succ, Int.mul_add, Int.mul_comm,
    Int.mul_left_comm, Int.mul_assoc]
  have hmid : b * (t * ((Q - t) * 2)) = 2 * (b * (t * (Q - t))) := by
    simp [Int.mul_assoc, Int.mul_comm]
  rw [hmid]
  omega

theorem dual_tangent_degree_two (a b c Q t : Int) :
    tangentValues (dualLayers Q t 2 [(a, 0), (b, 0), (c, 0)]) =
      [Q * bernsteinDerivativeNumerator 2 [a, b, c] Q t] := by
  have h := tangentValues_dualLayers (Q := Q) (t := t) 1 [a, b, c]
  simpa [dualLayers, scaleValues, exactLayers, exactLayer, adjacentDrops,
    bernsteinDerivativeNumerator_degree_two, weighted,
    Int.neg_mul, Int.mul_neg, Int.mul_assoc, Int.mul_comm,
    Int.mul_left_comm] using h

/-- The existing dual recurrence carries Q times the ordinary derivative
numerator, since `dualStep` injects `Q * (b - a)` at each layer. -/
theorem dual_tangent_degree_one (a b Q t : Int) :
    tangentValues (dualLayer Q t [(a, 0), (b, 0)]) =
      [Q * bernsteinDerivativeNumerator 1 [a, b] Q t] := by
  simp [dualLayer, dualStep, tangentValues, weighted,
    bernsteinDerivativeNumerator_degree_one]

end SAV.BernsteinPolynomial
