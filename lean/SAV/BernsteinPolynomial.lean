import SAV.DerivativeIdentity

/-!
The real-parameter Bernstein polynomial written with integer coefficients
and an integer parameter numerator. This file deliberately uses only Lean's
core list and integer library; `binomial` supplies the Pascal recurrence
normally provided by a combinatorics package.

For now, the sum and derivative formulas are defined for every degree, while
the bridge lemmas below are proved through degree two. The general bridge
requires finite-sum reindexing arguments and remains open. The dual tangent
uses the parameter numerator `t`, so it represents `Q` times the ordinary
derivative with respect to `t`.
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

def bernsteinNumerator (n : Nat) (controls : List Int) (Q t : Int) : Int :=
  sumNatRange (n + 1) fun i =>
    (controls.getD i 0) * (binomial n i : Int) * t ^ i * (Q - t) ^ (n - i)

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
