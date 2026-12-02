import SAV.ShapeBounds

/-!
Forward-mode differentiation for the exact de Casteljau recurrence. A dual
control stores the exact blend numerator and a derivative numerator with the
same power-of-Q denominator. The resulting identity is the algebraic core of
the Bernstein derivative-control formula.
-/

namespace SAV.DerivativeIdentity

open SAV.ConcreteBlend
open SAV.ShapeBounds

abbrev DualControl := Int × Int

def primalValues (row : List DualControl) : List Int := row.map Prod.fst
def tangentValues (row : List DualControl) : List Int := row.map Prod.snd

def scaleValues (k : Int) (values : List Int) : List Int := values.map (fun x => k * x)

def addValues : List Int → List Int → List Int
  | a :: as, b :: bs => (a + b) :: addValues as bs
  | _, _ => []

def dualStep (Q t : Int) (a b : DualControl) : DualControl :=
  (weighted Q t a.1 b.1, weighted Q t a.2 b.2 + Q * (b.1 - a.1))

def dualLayer (Q t : Int) : List DualControl → List DualControl
  | a :: b :: rest => dualStep Q t a b :: dualLayer Q t (b :: rest)
  | _ => []

def dualLayers (Q t : Int) : Nat → List DualControl → List DualControl
  | 0, row => row
  | n + 1, row => dualLayer Q t (dualLayers Q t n row)

theorem weighted_scale_left {Q t k x y : Int} :
    weighted Q t (k * x) (k * y) = k * weighted Q t x y := by
  simp [weighted, Int.mul_sub, Int.mul_add, Int.mul_comm, Int.mul_left_comm] <;> omega

theorem exactLayer_scale {Q t k : Int} (values : List Int) :
    exactLayer Q t (scaleValues k values) = scaleValues k (exactLayer Q t values) := by
  induction values with
  | nil => rfl
  | cons a values ih =>
      cases values with
      | nil => rfl
      | cons b rest =>
          change weighted Q t (k * a) (k * b) ::
              exactLayer Q t (scaleValues k (b :: rest)) =
            scaleValues k (weighted Q t a b :: exactLayer Q t (b :: rest))
          simp only [scaleValues, List.map_cons]
          rw [weighted_scale_left]
          change k * weighted Q t a b :: exactLayer Q t (scaleValues k (b :: rest)) =
            k * weighted Q t a b :: scaleValues k (exactLayer Q t (b :: rest))
          rw [ih]

theorem exactLayers_scale {Q t k : Int} (n : Nat) (values : List Int) :
    exactLayers Q t n (scaleValues k values) =
      scaleValues k (exactLayers Q t n values) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [exactLayers]
      rw [ih, exactLayer_scale]

theorem exactLayer_zeroMap {Q t : Int} (values : List Int) :
    exactLayer Q t (values.map fun _ => 0) =
      (adjacentDrops values).map fun _ => 0 := by
  induction values with
  | nil => rfl
  | cons a values ih =>
      cases values with
      | nil => rfl
      | cons b rest =>
          change weighted Q t 0 0 :: exactLayer Q t ((b :: rest).map fun _ => 0) =
            0 :: ((adjacentDrops (b :: rest)).map fun _ => 0)
          have hzero : weighted Q t 0 0 = 0 := by simp [weighted]
          rw [hzero, ih]

theorem addValues_scale {k l : Int} (values : List Int) :
    addValues (scaleValues k values) (scaleValues l values) =
      scaleValues (k + l) values := by
  induction values with
  | nil => rfl
  | cons a values ih =>
      change (k * a + l * a) ::
          addValues (scaleValues k values) (scaleValues l values) =
        (k + l) * a :: scaleValues (k + l) values
      rw [ih]
      simp [Int.add_mul]

def tangentFactor (Q : Int) : Nat → Int
  | 0 => -Q
  | n + 1 => tangentFactor Q n - Q

theorem tangentFactor_formula {Q : Int} (n : Nat) :
    tangentFactor Q n = -(↑(n + 1) * Q) := by
  induction n with
  | zero => simp [tangentFactor]
  | succ n ih =>
      change tangentFactor Q n - Q = -((↑(n + 1 + 1) : Int) * Q)
      rw [ih]
      have hn : (↑(n + 1 + 1) : Int) = (↑(n + 1) : Int) + 1 := by omega
      rw [hn]
      rw [Int.add_mul]
      omega

theorem primalValues_dualLayer {Q t : Int} (row : List DualControl) :
    primalValues (dualLayer Q t row) = exactLayer Q t (primalValues row) := by
  induction row with
  | nil => rfl
  | cons a row ih =>
      cases row with
      | nil => rfl
      | cons b rest =>
          change weighted Q t a.1 b.1 :: primalValues (dualLayer Q t (b :: rest)) =
            weighted Q t a.1 b.1 :: exactLayer Q t (primalValues (b :: rest))
          rw [ih]

theorem primalValues_dualLayers {Q t : Int} (n : Nat) (controls : List Int) :
    primalValues (dualLayers Q t n (controls.map fun c => (c, 0))) =
      exactLayers Q t n controls := by
  induction n with
  | zero => simp [dualLayers, primalValues, exactLayers, Function.comp_def]
  | succ n ih =>
      simp only [dualLayers]
      rw [primalValues_dualLayer, ih]
      rfl

theorem tangentValues_dualLayer {Q t : Int} (row : List DualControl) :
    tangentValues (dualLayer Q t row) =
      addValues
        (exactLayer Q t (tangentValues row))
        (scaleValues (-Q) (adjacentDrops (primalValues row))) := by
  induction row with
  | nil => rfl
  | cons a row ih =>
      cases row with
      | nil => rfl
      | cons b rest =>
          cases rest with
          | nil =>
              have hsign : Q * (b.1 - a.1) = (-Q) * (a.1 - b.1) := by
                calc
                  Q * (b.1 - a.1) = Q * (-(a.1 - b.1)) := by congr 1 <;> omega
                  _ = -(Q * (a.1 - b.1)) := by simp [Int.mul_neg]
                  _ = (-Q) * (a.1 - b.1) := by simp [Int.neg_mul]
              simp [dualLayer, tangentValues, primalValues, dualStep, exactLayer,
                adjacentDrops, addValues, scaleValues, hsign]
          | cons c tail =>
              change (weighted Q t a.2 b.2 + Q * (b.1 - a.1)) ::
                  tangentValues (dualLayer Q t (b :: c :: tail)) =
                addValues
                  (weighted Q t a.2 b.2 :: exactLayer Q t (tangentValues (b :: c :: tail)))
                  (scaleValues (-Q)
                    ((a.1 - b.1) :: adjacentDrops (primalValues (b :: c :: tail))))
              change (weighted Q t a.2 b.2 + Q * (b.1 - a.1)) ::
                  tangentValues (dualLayer Q t (b :: c :: tail)) =
                (weighted Q t a.2 b.2 + (-Q) * (a.1 - b.1)) ::
                  addValues (exactLayer Q t (tangentValues (b :: c :: tail)))
                    (scaleValues (-Q)
                      (adjacentDrops (primalValues (b :: c :: tail))))
              rw [List.cons.injEq]
              constructor
              · have hsign : Q * (b.1 - a.1) = (-Q) * (a.1 - b.1) := by
                  calc
                    Q * (b.1 - a.1) = Q * (-(a.1 - b.1)) := by congr 1 <;> omega
                    _ = -(Q * (a.1 - b.1)) := by simp [Int.mul_neg]
                    _ = (-Q) * (a.1 - b.1) := by simp [Int.neg_mul]
                rw [hsign]
              · exact ih

theorem addValues_zero_left {xs ys : List Int} (hlen : xs.length = ys.length) :
    addValues (xs.map fun _ => 0) ys = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [addValues] at hlen ⊢
  | cons x xs ih =>
      cases ys with
      | nil => simp at hlen
      | cons y ys =>
          simp only [List.map_cons, addValues, Int.zero_add]
          congr 1
          apply ih
          simp at hlen
          omega

theorem tangentValues_dualLayer_zero {Q t : Int} (controls : List Int) :
    tangentValues (dualLayer Q t (controls.map fun c => (c, 0))) =
      scaleValues (-Q) (adjacentDrops controls) := by
  rw [tangentValues_dualLayer]
  have hprimal : primalValues (controls.map fun c => (c, 0)) = controls := by
    simp [primalValues, Function.comp_def]
  rw [hprimal]
  -- The initial tangent row is zero; the first summand therefore vanishes.
  have hzero :
      exactLayer Q t (tangentValues (controls.map fun c => (c, 0))) =
        (adjacentDrops controls).map fun _ => 0 := by
    simpa [tangentValues, Function.comp_def] using
      exactLayer_zeroMap (Q := Q) (t := t) controls
  rw [hzero]
  have hlen :
      (adjacentDrops controls).length =
        (scaleValues (-Q) (adjacentDrops controls)).length := by
    simp [scaleValues]
  exact @addValues_zero_left
    (adjacentDrops controls)
    (scaleValues (-Q) (adjacentDrops controls)) hlen

theorem tangentValues_dualLayers {Q t : Int} (n : Nat) (controls : List Int) :
    tangentValues (dualLayers Q t (n + 1) (controls.map fun c => (c, 0))) =
      scaleValues (-((↑(n + 1) : Int) * Q))
        (exactLayers Q t n (adjacentDrops controls)) := by
  induction n with
  | zero =>
      simpa [dualLayers, exactLayers] using tangentValues_dualLayer_zero
        (Q := Q) (t := t) controls
  | succ n ih =>
      change tangentValues
          (dualLayer Q t (dualLayers Q t (n + 1) (controls.map fun c => (c, 0)))) =
        scaleValues (-((↑(n + 1 + 1) : Int) * Q))
          (exactLayers Q t (n + 1) (adjacentDrops controls))
      rw [tangentValues_dualLayer]
      rw [primalValues_dualLayers]
      rw [adjacentDrops_exactLayers]
      rw [ih]
      rw [exactLayer_scale]
      simp only [exactLayers]
      rw [addValues_scale]
      congr 1
      have hn : (↑(n + 1 + 1) : Int) = (↑(n + 1) : Int) + 1 := by omega
      rw [hn]
      simp only [Int.add_mul, Int.one_mul]
      omega

theorem tangentValues_nonpos_of_decreasing {Q t : Int}
    (hQ : 0 < Q) (ht : 0 ≤ t) (htQ : t ≤ Q)
    (n : Nat) (controls : List Int)
    (hdecreasing : ∀ d ∈ adjacentDrops controls, 0 ≤ d) :
    ∀ z ∈ tangentValues (dualLayers Q t (n + 1)
      (controls.map fun c => (c, 0))), z ≤ 0 := by
  rw [tangentValues_dualLayers]
  intro z hz
  rcases List.mem_map.mp hz with ⟨d, hd, rfl⟩
  have hdNonneg : 0 ≤ d :=
    exactLayers_nonneg ht htQ n (adjacentDrops controls) hdecreasing d hd
  have hnNonneg : 0 ≤ (↑(n + 1) : Int) := by omega
  have hQNonneg : 0 ≤ Q := by omega
  have hproduct : 0 ≤ (↑(n + 1) : Int) * Q :=
    Int.mul_nonneg hnNonneg hQNonneg
  have hfactor : -((↑(n + 1) : Int) * Q) ≤ 0 := by omega
  exact Int.mul_nonpos_of_nonpos_of_nonneg hfactor hdNonneg

end SAV.DerivativeIdentity
