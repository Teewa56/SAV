import SAV.BlendError

/-!
Exact convex blending preserves intervals. Applied to the Bernstein derivative
control values, this is the core implication from per-control slope checks to
the corresponding derivative bounds. It also proves the discrete identity
between adjacent de Casteljau row differences and blended control differences.
The classical polynomial derivative identity remains to be formalized.
-/

namespace SAV.ShapeBounds

open SAV.ConcreteBlend

def exactLayer (Q t : Int) : List Int → List Int
  | a :: b :: rest => weighted Q t a b :: exactLayer Q t (b :: rest)
  | _ => []

def exactLayers (Q t : Int) : Nat → List Int → List Int
  | 0, values => values
  | n + 1, values => exactLayer Q t (exactLayers Q t n values)

def adjacentDrops : List Int → List Int
  | a :: b :: rest => (a - b) :: adjacentDrops (b :: rest)
  | _ => []

def secondDifferences (controls : List Int) : List Int :=
  adjacentDrops (adjacentDrops controls)

theorem secondDifference_control_formula {a b c : Int} :
    (a - b) - (b - c) = a - 2 * b + c := by omega

theorem weighted_difference_identity {Q t a b c : Int} :
    weighted Q t a b - weighted Q t b c = weighted Q t (a - b) (b - c) := by
  simp [weighted, Int.mul_sub, Int.mul_comm] <;> omega

theorem adjacentDrops_exactLayer {Q t : Int} :
    ∀ values, adjacentDrops (exactLayer Q t values) =
      exactLayer Q t (adjacentDrops values) := by
  intro values
  induction values with
  | nil => rfl
  | cons a values ih =>
      cases values with
      | nil => rfl
      | cons b rest =>
          cases rest with
          | nil => rfl
          | cons c tail =>
              change (weighted Q t a b - weighted Q t b c) ::
                  adjacentDrops (exactLayer Q t (b :: c :: tail)) =
                weighted Q t (a - b) (b - c) ::
                  exactLayer Q t (adjacentDrops (b :: c :: tail))
              rw [weighted_difference_identity, ih]

theorem adjacentDrops_exactLayers {Q t : Int} (n : Nat) (values : List Int) :
    adjacentDrops (exactLayers Q t n values) =
      exactLayers Q t n (adjacentDrops values) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [exactLayers]
      rw [adjacentDrops_exactLayer, ih]

theorem adjacentDrops_length :
    ∀ values : List Int, (adjacentDrops values).length = values.length - 1 := by
  intro values
  induction values with
  | nil => simp [adjacentDrops]
  | cons a values ih =>
      cases values with
      | nil => simp [adjacentDrops]
      | cons b rest =>
          simp only [adjacentDrops, List.length_cons]
          rw [ih]
          have htail : (b :: rest).length - 1 = rest.length := by simp
          rw [htail]
          omega

theorem exactLayer_length (Q t : Int) :
    ∀ values : List Int, (exactLayer Q t values).length = values.length - 1 := by
  intro values
  induction values with
  | nil => simp [exactLayer]
  | cons a values ih =>
      cases values with
      | nil => simp [exactLayer]
      | cons b rest =>
          simp only [exactLayer, List.length_cons]
          rw [ih]
          have htail : (b :: rest).length - 1 = rest.length := by simp
          rw [htail]
          omega

theorem exactLayer_getD {Q t : Int} (values : List Int) (i : Nat)
    (hi : i + 1 < values.length) :
    (exactLayer Q t values).getD i 0 =
      weighted Q t (values.getD i 0) (values.getD (i + 1) 0) := by
  induction values generalizing i with
  | nil => simp at hi
  | cons a values ih =>
      cases i with
      | zero =>
          cases values with
          | nil => simp at hi
          | cons b rest =>
              simp [exactLayer]
      | succ i =>
          cases values with
          | nil => simp at hi
          | cons b rest =>
              have hi' : i + 1 < (b :: rest).length := by
                change i + 2 < rest.length + 2 at hi
                change i + 1 < rest.length + 1
                omega
              simpa [exactLayer] using ih (i := i) hi'

theorem exactLayers_length (Q t : Int) :
    ∀ n (values : List Int), n ≤ values.length →
      (exactLayers Q t n values).length = values.length - n := by
  intro n
  induction n with
  | zero => intro values _; simp [exactLayers]
  | succ n ih =>
      intro values hn
      have hPrevious := ih values (by omega)
      simp only [exactLayers]
      rw [exactLayer_length Q t (exactLayers Q t n values)]
      rw [hPrevious]
      omega

theorem exactLayer_nonneg {Q t : Int} (ht : 0 ≤ t) (htQ : t ≤ Q)
    (values : List Int) (hvalues : ∀ x ∈ values, 0 ≤ x) :
    ∀ x ∈ exactLayer Q t values, 0 ≤ x := by
  have hleft : 0 ≤ Q - t := by omega
  induction values with
  | nil => simp [exactLayer]
  | cons a values ih =>
      cases values with
      | nil => simp [exactLayer]
      | cons b rest =>
          intro x hx
          simp only [exactLayer, List.mem_cons] at hx
          rcases hx with hx | hx
          · subst x
            unfold weighted
            exact Int.add_nonneg
              (Int.mul_nonneg hleft (hvalues a (by simp)))
              (Int.mul_nonneg ht (hvalues b (by simp)))
          · apply ih
            · intro z hz
              exact hvalues z (by simp [hz])
            · exact hx

theorem exactLayers_nonneg {Q t : Int} (ht : 0 ≤ t) (htQ : t ≤ Q) :
    ∀ n values, (∀ x ∈ values, 0 ≤ x) →
      ∀ x ∈ exactLayers Q t n values, 0 ≤ x := by
  intro n
  induction n with
  | zero => intro values hvalues x hx; simpa [exactLayers] using hvalues x hx
  | succ n ih =>
      intro values hvalues x hx
      have hPrevious : ∀ y ∈ exactLayers Q t n values, 0 ≤ y := ih values hvalues
      exact exactLayer_nonneg ht htQ (exactLayers Q t n values) hPrevious x hx

theorem exact_curvature_controls_nonneg {Q t : Int}
    (ht : 0 ≤ t) (htQ : t ≤ Q) (n : Nat) (controls : List Int)
    (hConvex : ∀ c ∈ secondDifferences controls, 0 ≤ c) :
    ∀ c ∈ exactLayers Q t n (secondDifferences controls), 0 ≤ c :=
  exactLayers_nonneg ht htQ n (secondDifferences controls) hConvex

theorem deCasteljau_row_pair_difference {Q t : Int} (n : Nat)
    (controls : List Int) (hlen : controls.length = n + 2) :
    ∃ a b d,
      exactLayers Q t n controls = [a, b] ∧
      exactLayers Q t n (adjacentDrops controls) = [d] ∧
      d = a - b := by
  have hrowLength : (exactLayers Q t n controls).length = 2 := by
    have h := exactLayers_length Q t n controls (by rw [hlen]; omega)
    rw [hlen] at h
    have hn : n + 2 - n = 2 := by omega
    rw [hn] at h
    exact h
  have hdropLength : (adjacentDrops controls).length = n + 1 := by
    rw [adjacentDrops_length, hlen]
    omega
  have hderivativeLength :
      (exactLayers Q t n (adjacentDrops controls)).length = 1 := by
    have h := exactLayers_length Q t n (adjacentDrops controls) (by rw [hdropLength]; omega)
    rw [hdropLength] at h
    have hn : n + 1 - n = 1 := by omega
    rw [hn] at h
    exact h
  have hAdjacent := adjacentDrops_exactLayers (Q := Q) (t := t) n controls
  cases hrow : exactLayers Q t n controls with
  | nil => simp [hrow] at hrowLength
  | cons a tail =>
      cases tail with
      | nil => simp [hrow] at hrowLength
      | cons b tail =>
          cases tail with
          | nil =>
              cases hdrops : exactLayers Q t n (adjacentDrops controls) with
              | nil => simp [hdrops] at hderivativeLength
              | cons d rest =>
                  cases rest with
                  | nil =>
                      have hEq : [a - b] = [d] := by
                        simpa [hrow, hdrops, adjacentDrops] using hAdjacent
                      have hd : d = a - b := by simpa using hEq.symm
                      exact ⟨a, b, d, rfl, rfl, hd⟩
                  | cons d' rest' => simp [hdrops] at hderivativeLength
          | cons b' tail' => simp [hrow] at hrowLength

def inScaledRange (L U S value : Int) : Prop :=
  S * L ≤ value ∧ value ≤ S * U

theorem weighted_preserves_range {Q t S L U x y : Int}
    (ht : 0 ≤ t) (htQ : t ≤ Q)
    (hx : inScaledRange L U S x) (hy : inScaledRange L U S y) :
    inScaledRange L U (Q * S) (weighted Q t x y) := by
  have hleft : 0 ≤ Q - t := by omega
  have hlowerX := Int.mul_le_mul_of_nonneg_left hx.1 hleft
  have hlowerY := Int.mul_le_mul_of_nonneg_left hy.1 ht
  have hupperX := Int.mul_le_mul_of_nonneg_left hx.2 hleft
  have hupperY := Int.mul_le_mul_of_nonneg_left hy.2 ht
  have hweights : (Q - t) * (S * L) + t * (S * L) = Q * (S * L) := by
    rw [Int.sub_mul]
    omega
  have hweights' : (Q - t) * (S * U) + t * (S * U) = Q * (S * U) := by
    rw [Int.sub_mul]
    omega
  constructor
  · change (Q * S) * L ≤ weighted Q t x y
    rw [weighted]
    calc
      (Q * S) * L = Q * (S * L) := by simp [Int.mul_assoc]
      _ = (Q - t) * (S * L) + t * (S * L) := hweights.symm
      _ ≤ (Q - t) * x + t * y := Int.add_le_add hlowerX hlowerY
  · change weighted Q t x y ≤ (Q * S) * U
    rw [weighted]
    calc
      (Q - t) * x + t * y ≤ (Q - t) * (S * U) + t * (S * U) :=
        Int.add_le_add hupperX hupperY
      _ = Q * (S * U) := hweights'
      _ = (Q * S) * U := by simp [Int.mul_assoc]

theorem exactLayer_preserves_range {Q t S L U : Int}
    (ht : 0 ≤ t) (htQ : t ≤ Q)
    (values : List Int) (hvalues : ∀ x ∈ values, inScaledRange L U S x) :
    ∀ x ∈ exactLayer Q t values, inScaledRange L U (Q * S) x := by
  induction values with
  | nil => simp [exactLayer]
  | cons a values ih =>
      cases values with
      | nil => simp [exactLayer]
      | cons b rest =>
          intro x hx
          simp only [exactLayer, List.mem_cons] at hx
          rcases hx with hx | hx
          · subst x
            exact weighted_preserves_range ht htQ
              (hvalues a (by simp)) (hvalues b (by simp))
          · apply ih
            · intro z hz
              exact hvalues z (by simp [hz])
            · exact hx

theorem exactLayers_preserves_range {Q t L U : Int}
    (ht : 0 ≤ t) (htQ : t ≤ Q) :
    ∀ n values, (∀ x ∈ values, inScaledRange L U 1 x) →
      ∀ x ∈ exactLayers Q t n values,
        inScaledRange L U (layerScale Q n) x := by
  intro n
  induction n with
  | zero =>
      intro values hvalues x hx
      simpa [exactLayers, layerScale] using hvalues x hx
  | succ n ih =>
      intro values hvalues x hx
      have hPrevious : ∀ z ∈ exactLayers Q t n values,
          inScaledRange L U (layerScale Q n) z := ih values hvalues
      simpa [exactLayers, layerScale] using
        exactLayer_preserves_range ht htQ (exactLayers Q t n values) hPrevious x hx

theorem exact_deCasteljau_interval {Q t L U : Int}
    (ht : 0 ≤ t) (htQ : t ≤ Q)
    (degree : Nat) (values : List Int) (hlen : values.length = degree + 1)
    (hvalues : ∀ x ∈ values, L ≤ x ∧ x ≤ U) :
    ∃ x ∈ exactLayers Q t degree values,
      Q ^ degree * L ≤ x ∧ x ≤ Q ^ degree * U := by
  have hInitial : ∀ x ∈ values, inScaledRange L U 1 x := by
    intro x hx
    simpa [inScaledRange] using hvalues x hx
  have hLength : (exactLayers Q t degree values).length = 1 := by
    rw [exactLayers_length Q t degree values]
    · rw [hlen]
      omega
    · rw [hlen]
      omega
  cases hresult : exactLayers Q t degree values with
  | nil => simp [hresult] at hLength
  | cons x rest =>
      have hrest : rest = [] := by
        cases rest with
        | nil => rfl
        | cons y tail => simp [hresult] at hLength
      refine ⟨x, ?_, ?_⟩
      · simp
      · have hBound := exactLayers_preserves_range ht htQ degree values hInitial x
          (by simp [hresult])
        simpa [layerScale_eq_pow, inScaledRange] using hBound

/-!
`scaledSlope` puts slope numerators with different rational denominators onto
the shared denominator `mDen * maxDen`, so the hook's two cross-product checks
can be propagated through one common integer blend.
-/
def scaledSlope (mDen maxDen d : Int) : Int := d * mDen * maxDen

theorem accepted_slope_control_bounds {width mNum mDen maxNum maxDen d : Int}
    (hmDen : 0 < mDen) (hmaxDen : 0 < maxDen)
    (hLower : mNum * width ≤ d * mDen)
    (hUpper : d * maxDen ≤ maxNum * width) :
    mNum * width * maxDen ≤ scaledSlope mDen maxDen d ∧
      scaledSlope mDen maxDen d ≤ maxNum * width * mDen := by
  constructor
  · have h := Int.mul_le_mul_of_nonneg_right (c := maxDen) hLower (by omega)
    simpa [scaledSlope] using h
  · have h := Int.mul_le_mul_of_nonneg_right (c := mDen) hUpper (by omega)
    have hleft : (d * maxDen) * mDen = d * mDen * maxDen := by
      simp [Int.mul_comm, Int.mul_left_comm]
    rw [hleft] at h
    simpa [scaledSlope] using h

theorem derivative_control_interval_from_checks {Q t mNum mDen maxNum maxDen : Int}
    (ht : 0 ≤ t) (htQ : t ≤ Q)
    (hmDen : 0 < mDen) (hmaxDen : 0 < maxDen)
    (degree : Nat) (drops : List Int) (hlen : drops.length = degree + 1)
    (hchecks : ∀ d ∈ drops,
      mNum * width ≤ d * mDen ∧ d * maxDen ≤ maxNum * width) :
    ∃ v ∈ exactLayers Q t degree (drops.map (scaledSlope mDen maxDen)),
      Q ^ degree * (mNum * width * maxDen) ≤ v ∧
        v ≤ Q ^ degree * (maxNum * width * mDen) := by
  have hscaled : ∀ z ∈ drops.map (scaledSlope mDen maxDen),
      mNum * width * maxDen ≤ z ∧ z ≤ maxNum * width * mDen := by
    intro z hz
    simp only [List.mem_map] at hz
    rcases hz with ⟨d, hd, rfl⟩
    exact accepted_slope_control_bounds hmDen hmaxDen (hchecks d hd).1 (hchecks d hd).2
  exact exact_deCasteljau_interval ht htQ degree
    (drops.map (scaledSlope mDen maxDen)) (by simp [hlen]) hscaled

end SAV.ShapeBounds
