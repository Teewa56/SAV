import SAV.ConcreteBlend

/-!
The upward-rounded blend uses `ceilDiv` at every de Casteljau layer. This
lemma isolates the integer rounding fact needed to bound the error contributed
by one such division.
-/

namespace SAV.ConcreteBlend

/-! `weighted` is the exact numerator of one parameter blend. -/
def weighted (Q t x y : Int) : Int := (Q - t) * x + t * y

def roundedBlend (Q t x y : Int) : Int := ceilDiv (weighted Q t x y) Q

theorem roundedBlend_eq_blend {Q t x y : Int} (ht0 : 0 ≤ t) (htQ : t ≤ Q) :
    roundedBlend Q t x y = blend Q t x y := by
  simp [roundedBlend, blend, weighted, numerator, clamp_eq_self ht0 htQ]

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

theorem roundedBlend_error_step {Q t S B x y ex ey : Int}
    (hQ : 0 < Q) (ht : 0 ≤ t) (htQ : t ≤ Q) (hS : 0 ≤ S)
    (hx : 0 ≤ S * x - ex) (hxB : S * x - ex ≤ B)
    (hy : 0 ≤ S * y - ey) (hyB : S * y - ey ≤ B) :
    0 ≤ (Q * S) * roundedBlend Q t x y - weighted Q t ex ey ∧
      (Q * S) * roundedBlend Q t x y - weighted Q t ex ey ≤
        Q * B + S * (Q - 1) := by
  let b := roundedBlend Q t x y
  have hres := ceilDiv_residual (n := weighted Q t x y) hQ
  have hresUpper : Q * b - weighted Q t x y ≤ Q - 1 := by
    dsimp [b, roundedBlend] at hres ⊢
    omega
  have hidentity :
      (Q * S) * b - weighted Q t ex ey =
        S * (Q * b - weighted Q t x y) +
          (Q - t) * (S * x - ex) + t * (S * y - ey) := by
    simp [weighted, Int.mul_sub, Int.mul_add,
      Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] <;> omega
  rw [hidentity]
  constructor
  · have hleft : 0 ≤ S * (Q * b - weighted Q t x y) :=
      Int.mul_nonneg hS hres.1
    have hmid : 0 ≤ (Q - t) * (S * x - ex) :=
      Int.mul_nonneg (by omega) hx
    have hright : 0 ≤ t * (S * y - ey) := Int.mul_nonneg ht hy
    omega
  · have hmid : (Q - t) * (S * x - ex) ≤ (Q - t) * B :=
      Int.mul_le_mul_of_nonneg_left hxB (by omega)
    have hright : t * (S * y - ey) ≤ t * B :=
      Int.mul_le_mul_of_nonneg_left hyB ht
    have hweights : (Q - t) * B + t * B = Q * B := by
      rw [Int.sub_mul]
      omega
    have hround : S * (Q * b - weighted Q t x y) ≤ S * (Q - 1) :=
      Int.mul_le_mul_of_nonneg_left hresUpper hS
    omega

abbrev ErrorPair := Int × Int

def pairStep (Q t : Int) (a b : ErrorPair) : ErrorPair :=
  (roundedBlend Q t a.1 b.1, weighted Q t a.2 b.2)

def pairLayer (Q t : Int) : List ErrorPair → List ErrorPair
  | a :: b :: rest => pairStep Q t a b :: pairLayer Q t (b :: rest)
  | _ => []

def pairLayers (Q t : Int) : Nat → List ErrorPair → List ErrorPair
  | 0, pairs => pairs
  | n + 1, pairs => pairLayer Q t (pairLayers Q t n pairs)

def layerScale (Q : Int) : Nat → Int
  | 0 => 1
  | n + 1 => Q * layerScale Q n

def layerBound (Q : Int) : Nat → Int
  | 0 => 0
  | n + 1 => Q * layerBound Q n + layerScale Q n * (Q - 1)

def hasErrorBound (S B : Int) (p : ErrorPair) : Prop :=
  0 ≤ S * p.1 - p.2 ∧ S * p.1 - p.2 ≤ B

/-!
The second component of each pair is the exact numerator at denominator
`Q^n`; the first is the integer computed by rounded blends. `layerScale` and
`layerBound` track the common denominator and the accumulated rounding error.
-/

theorem layerScale_nonneg {Q : Int} (hQ : 0 < Q) : ∀ n, 0 ≤ layerScale Q n := by
  intro n
  induction n with
  | zero => simp [layerScale]
  | succ n ih => simp [layerScale]; exact Int.mul_nonneg (by omega) ih

theorem layerScale_eq_pow (Q : Int) : ∀ n, layerScale Q n = Q ^ n := by
  intro n
  induction n with
  | zero => simp [layerScale]
  | succ n ih => simp [layerScale, ih, Int.pow_succ, Int.mul_comm]

theorem layerBound_nonneg {Q : Int} (hQ : 0 < Q) : ∀ n, 0 ≤ layerBound Q n := by
  intro n
  induction n with
  | zero => simp [layerBound]
  | succ n ih =>
      simp only [layerBound]
      apply Int.add_nonneg
      · exact Int.mul_nonneg (by omega) ih
      · exact Int.mul_nonneg (layerScale_nonneg hQ n) (by omega)

theorem layerBound_formula {Q : Int} (n : Nat) :
    layerBound Q (n + 1) = (↑(n + 1) : Int) * (Q - 1) * Q ^ n := by
  induction n with
  | zero => simp [layerBound, layerScale]
  | succ n ih =>
      change Q * layerBound Q (n + 1) + layerScale Q (n + 1) * (Q - 1) =
        (↑(n + 1 + 1) : Int) * (Q - 1) * Q ^ (n + 1)
      rw [ih]
      rw [layerScale_eq_pow, Int.pow_succ]
      simp only [Int.natCast_succ]
      simp [Int.mul_assoc, Int.mul_comm, Int.add_mul]
      rw [← Int.mul_add]
      congr 1
      rw [← Int.mul_add]

theorem pairStep_hasErrorBound {Q t S B : Int} (hQ : 0 < Q)
    (ht : 0 ≤ t) (htQ : t ≤ Q) (hS : 0 ≤ S)
    {a b : ErrorPair} (ha : hasErrorBound S B a) (hb : hasErrorBound S B b) :
    hasErrorBound (Q * S) (Q * B + S * (Q - 1)) (pairStep Q t a b) := by
  exact roundedBlend_error_step hQ ht htQ hS ha.1 ha.2 hb.1 hb.2

theorem pairLayer_preserves {Q t S B : Int} (hQ : 0 < Q)
    (ht : 0 ≤ t) (htQ : t ≤ Q) (hS : 0 ≤ S)
    (pairs : List ErrorPair) (hPairs : ∀ p ∈ pairs, hasErrorBound S B p) :
    ∀ p ∈ pairLayer Q t pairs,
      hasErrorBound (Q * S) (Q * B + S * (Q - 1)) p := by
  induction pairs with
  | nil => simp [pairLayer]
  | cons a pairs ih =>
      cases pairs with
      | nil => simp [pairLayer]
      | cons b rest =>
          intro p hp
          simp only [pairLayer, List.mem_cons] at hp
          rcases hp with hp | hp
          · subst p
            exact pairStep_hasErrorBound hQ ht htQ hS
              (hPairs a (by simp)) (hPairs b (by simp))
          · apply ih
            · intro z hz
              exact hPairs z (by simp [hz])
            · exact hp

theorem pairLayers_hasErrorBound {Q t : Int} (hQ : 0 < Q)
    (ht : 0 ≤ t) (htQ : t ≤ Q) :
    ∀ n pairs, (∀ p ∈ pairs, hasErrorBound 1 0 p) →
      ∀ p ∈ pairLayers Q t n pairs,
        hasErrorBound (layerScale Q n) (layerBound Q n) p := by
  intro n
  induction n with
  | zero =>
      intro pairs hp p hmem
      simpa [pairLayers, layerScale, layerBound] using hp p hmem
  | succ n ih =>
      intro pairs hp p hmem
      have hPrevious :
          ∀ z ∈ pairLayers Q t n pairs,
            hasErrorBound (layerScale Q n) (layerBound Q n) z := ih pairs hp
      have hScale : 0 ≤ layerScale Q n := layerScale_nonneg hQ n
      simpa [pairLayers, layerScale, layerBound] using
        pairLayer_preserves hQ ht htQ hScale (pairLayers Q t n pairs) hPrevious p hmem

theorem pairLayer_length (_Q t : Int) :
    ∀ pairs : List ErrorPair, (pairLayer Q t pairs).length = pairs.length - 1 := by
  intro pairs
  induction pairs with
  | nil => simp [pairLayer]
  | cons a pairs ih =>
      cases pairs with
      | nil => simp [pairLayer]
      | cons b rest =>
          simp only [pairLayer, List.length_cons]
          rw [ih]
          have htail : (b :: rest).length - 1 = rest.length := by simp
          rw [htail]
          omega

theorem pairLayers_length (Q t : Int) :
    ∀ n (pairs : List ErrorPair), n ≤ pairs.length →
      (pairLayers Q t n pairs).length = pairs.length - n := by
  intro n
  induction n with
  | zero => intro pairs _; simp [pairLayers]
  | succ n ih =>
      intro pairs hn
      have hPrev := ih pairs (by omega)
      simp only [pairLayers]
      rw [pairLayer_length Q t (pairLayers Q t n pairs)]
      rw [hPrev]
      omega

theorem finalRound_error_bound {G S B c e : Int}
    (hG : 0 < G) (hS : 0 ≤ S)
    (hc : 0 ≤ S * c - e) (hcB : S * c - e ≤ B) :
    0 ≤ (S * G) * ceilDiv c G - e ∧
      (S * G) * ceilDiv c G - e ≤ S * (G - 1) + B := by
  have hres := ceilDiv_residual (n := c) hG
  have hresUpper : G * ceilDiv c G - c ≤ G - 1 := by omega
  have hidentity :
      (S * G) * ceilDiv c G - e = S * (G * ceilDiv c G - c) + (S * c - e) := by
    simp [Int.mul_sub, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] <;> omega
  rw [hidentity]
  constructor
  · exact Int.add_nonneg (Int.mul_nonneg hS hres.1) hc
  · have hround := Int.mul_le_mul_of_nonneg_left hresUpper hS
    omega

theorem deCasteljau_error_bound {Q t G : Int} (hQ : 0 < Q)
    (ht : 0 ≤ t) (htQ : t ≤ Q) (hG : 0 < G)
    (degree : Nat) (controls : List Int) (hlen : controls.length = degree + 1) :
    ∃ p ∈ pairLayers Q t degree (controls.map fun c => (c, c)),
      0 ≤ (layerScale Q degree * G) * ceilDiv p.1 G - p.2 ∧
        (layerScale Q degree * G) * ceilDiv p.1 G - p.2 ≤
          layerScale Q degree * (G - 1) + layerBound Q degree := by
  let pairs : List ErrorPair := controls.map fun c => (c, c)
  have hInitial : ∀ p ∈ pairs, hasErrorBound 1 0 p := by
    intro p hp
    simp only [pairs, List.mem_map] at hp
    rcases hp with ⟨c, _, rfl⟩
    simp [hasErrorBound]
  have hPairsLen : pairs.length = controls.length := by simp [pairs]
  have hLength : (pairLayers Q t degree pairs).length = 1 := by
    rw [pairLayers_length Q t degree pairs]
    · rw [hPairsLen, hlen]
      omega
    · rw [hPairsLen, hlen]
      omega
  cases hresult : pairLayers Q t degree pairs with
  | nil => simp [hresult] at hLength
  | cons p rest =>
      have hrest : rest = [] := by
        cases rest with
        | nil => rfl
        | cons q tail => simp [hresult] at hLength
      refine ⟨p, ?_, ?_⟩
      · simp
      · have hBound := pairLayers_hasErrorBound hQ ht htQ degree pairs hInitial p
          (by simp [hresult])
        exact finalRound_error_bound hG (layerScale_nonneg hQ degree) hBound.1 hBound.2

theorem deCasteljau_error_bound_closed {Q t G : Int} (hQ : 0 < Q)
    (ht : 0 ≤ t) (htQ : t ≤ Q) (hG : 0 < G)
    (degree : Nat) (hdegree : 0 < degree)
    (controls : List Int) (hlen : controls.length = degree + 1) :
    ∃ p ∈ pairLayers Q t degree (controls.map fun c => (c, c)),
      0 ≤ (Q ^ degree * G) * ceilDiv p.1 G - p.2 ∧
        (Q ^ degree * G) * ceilDiv p.1 G - p.2 ≤
          Q ^ degree * (G - 1) + (↑degree : Int) * (Q - 1) * Q ^ (degree - 1) := by
  rcases deCasteljau_error_bound hQ ht htQ hG degree controls hlen with
    ⟨p, hp, hlo, hhi⟩
  refine ⟨p, hp, ?_, ?_⟩
  · simpa [layerScale_eq_pow] using hlo
  · cases degree with
    | zero => omega
    | succ n =>
        simpa [layerScale_eq_pow, layerBound_formula] using hhi

end SAV.ConcreteBlend
