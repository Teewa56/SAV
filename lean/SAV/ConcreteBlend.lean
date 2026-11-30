import Init.Omega
import SAV.LemmaM

/-!
Concrete order laws for the upward-rounded de Casteljau blend.

The parameter is clamped to `[0, Q]`, so the laws hold for every integer
parameter. On the evaluator's actual domain the clamp is the identity. For
ordered controls `y ≤ x`, the weighted-average definition is intended to be
identified with the Solidity step `x + trunc(t * (y - x) / Q)`.
-/

namespace SAV.ConcreteBlend

def clamp (Q t : Int) : Int :=
  if t < 0 then 0 else if Q < t then Q else t

def numerator (Q t x y : Int) : Int :=
  (Q - clamp Q t) * x + clamp Q t * y

def ceilDiv (n Q : Int) : Int := -((-n) / Q)

def blend (Q t x y : Int) : Int := ceilDiv (numerator Q t x y) Q

theorem clamp_nonneg {Q t : Int} (hQ : 0 < Q) : 0 ≤ clamp Q t := by
  by_cases ht : t < 0
  · simp [clamp, ht]
  · by_cases hQt : Q < t
    · simp [clamp, ht, hQt]
      omega
    · simp [clamp, ht, hQt]
      omega

theorem clamp_le {Q t : Int} (hQ : 0 < Q) : clamp Q t ≤ Q := by
  by_cases ht : t < 0
  · simp [clamp, ht]
    omega
  · by_cases hQt : Q < t
    · simp [clamp, ht, hQt]
    · simp [clamp, ht, hQt]
      omega

theorem clamp_mono {Q t t' : Int} (hQ : 0 < Q) (htt' : t ≤ t') :
    clamp Q t ≤ clamp Q t' := by
  by_cases ht : t < 0
  · by_cases ht' : t' < 0
    · simp [clamp, ht, ht']
    · by_cases hQt' : Q < t' <;> simp [clamp, ht, ht', hQt'] <;> omega
  · by_cases hQt : Q < t
    · have ht' : ¬ t' < 0 := by omega
      have hQt' : Q < t' := by omega
      simp [clamp, ht, hQt, ht', hQt']
    · have ht' : ¬ t' < 0 := by omega
      by_cases hQt' : Q < t'
      · simp [clamp, ht, hQt, ht', hQt']
        omega
      · simp [clamp, ht, hQt, ht', hQt']
        omega

theorem ceilDiv_mono {n n' Q : Int} (hQ : 0 < Q) (hn : n ≤ n') :
    ceilDiv n Q ≤ ceilDiv n' Q := by
  unfold ceilDiv
  apply Int.neg_le_neg
  apply Int.ediv_le_ediv hQ
  omega

theorem ceilDiv_add_mul {a b Q : Int} (hQ : 0 < Q) :
    ceilDiv (Q * a + b) Q = a + ceilDiv b Q := by
  unfold ceilDiv
  have harg : -(Q * a + b) = Q * (-a) + (-b) := by
    simp only [Int.neg_add]
    rw [Int.neg_mul_eq_mul_neg]
  rw [harg, Int.mul_add_ediv_left (-a) (-b) (Int.ne_of_gt hQ)]
  omega

theorem clamp_eq_self {Q t : Int} (ht0 : 0 ≤ t) (htQ : t ≤ Q) :
    clamp Q t = t := by
  unfold clamp
  simp only [ite_eq_right (Int.not_lt_of_ge ht0),
    ite_eq_right (Int.not_lt_of_ge htQ)]

theorem ceilDiv_eq_tdiv_of_nonpos {n Q : Int} (_hQ : 0 < Q) (hn : n ≤ 0) :
    ceilDiv n Q = Int.tdiv n Q := by
  unfold ceilDiv
  have hn' : 0 ≤ -n := by omega
  have hneg : (-n).tdiv Q = -(n.tdiv Q) := Int.neg_tdiv n Q
  rw [Int.tdiv_eq_ediv_of_nonneg hn'] at hneg
  omega

theorem blend_mono_values {Q t x y x' y' : Int} (hQ : 0 < Q)
    (hx : x ≤ x') (hy : y ≤ y') : blend Q t x y ≤ blend Q t x' y' := by
  unfold blend
  apply ceilDiv_mono hQ
  unfold numerator
  let c := clamp Q t
  have hc0 : 0 ≤ c := clamp_nonneg hQ
  have hQc : 0 ≤ Q - c := by
    have hct : clamp Q t ≤ Q := clamp_le (t := t) hQ
    omega
  have hxw : (Q - c) * x ≤ (Q - c) * x' :=
    Int.mul_le_mul_of_nonneg_left hx hQc
  have hyw : c * y ≤ c * y' := Int.mul_le_mul_of_nonneg_left hy hc0
  change (Q - c) * x + c * y ≤ (Q - c) * x' + c * y'
  calc
    (Q - c) * x + c * y = c * y + (Q - c) * x := by omega
    _ ≤ c * y + (Q - c) * x' := Int.add_le_add_left hxw _
    _ = (Q - c) * x' + c * y := by omega
    _ ≤ (Q - c) * x' + c * y' := Int.add_le_add_left hyw _

theorem blend_antitone_parameter {Q t t' x y : Int} (hQ : 0 < Q)
    (htt' : t ≤ t') (hyx : y ≤ x) : blend Q t' x y ≤ blend Q t x y := by
  unfold blend
  apply ceilDiv_mono hQ
  unfold numerator
  let c := clamp Q t
  let c' := clamp Q t'
  have hcc' : c ≤ c' := clamp_mono hQ htt'
  have hxy : 0 ≤ x - y := by omega
  have hmul : c * (x - y) ≤ c' * (x - y) :=
    Int.mul_le_mul_of_nonneg_right hcc' hxy
  calc
    (Q - c') * x + c' * y = Q * x - c' * (x - y) := by
      rw [Int.sub_mul, Int.mul_sub]
      omega
    _ ≤ Q * x - c * (x - y) := by
      exact Int.sub_le_sub_left hmul (Q * x)
    _ = (Q - c) * x + c * y := by
      rw [Int.sub_mul, Int.mul_sub]
      omega

theorem blend_eq_solidity_step {Q t x y : Int} (hQ : 0 < Q)
    (ht0 : 0 ≤ t) (htQ : t ≤ Q) (hyx : y ≤ x) :
    blend Q t x y = x + Int.tdiv (t * (y - x)) Q := by
  have hclamp : clamp Q t = t := clamp_eq_self ht0 htQ
  have hnum : numerator Q t x y = Q * x + t * (y - x) := by
    unfold numerator
    rw [hclamp, Int.sub_mul, Int.mul_sub]
    omega
  rw [blend, hnum, ceilDiv_add_mul hQ]
  apply congrArg (fun z : Int => x + z)
  apply ceilDiv_eq_tdiv_of_nonpos hQ
  apply Int.mul_nonpos_of_nonneg_of_nonpos ht0
  omega

def laws (Q : Int) (hQ : 0 < Q) : SAV.BlendLaws Int where
  blend := blend Q
  monotone_values := by
    intro t x y x' y' hx hy
    exact blend_mono_values hQ hx hy
  antitone_parameter := by
    intro t t' x y htt' hyx
    exact blend_antitone_parameter hQ htt' hyx

def solidityStep (Q t x y : Int) : Int := x + Int.tdiv (t * (y - x)) Q

def solidityNextLayer (Q : Int) (F : SAV.Family Int) : SAV.Family Int :=
  fun i t => solidityStep Q t (F i t) (F (Nat.succ i) t)

def solidityLayers (Q : Int) : Nat → SAV.Family Int → SAV.Family Int
  | 0, F => F
  | n + 1, F => solidityNextLayer Q (solidityLayers Q n F)

theorem solidityLayers_eq_abstract {Q t : Int} (hQ : 0 < Q)
    (ht0 : 0 ≤ t) (htQ : t ≤ Q) :
    ∀ n F i, SAV.Ordered F →
      solidityLayers Q n F i t = SAV.layers (laws Q hQ) n F i t := by
  intro n
  induction n with
  | zero =>
      intro F i _
      rfl
  | succ n ih =>
      intro F i hF
      have hOrderedLayer : SAV.Ordered (SAV.layers (laws Q hQ) n F) :=
        SAV.layers_ordered (laws Q hQ) n F hF
      simp only [solidityLayers, solidityNextLayer, solidityStep,
        SAV.layers, SAV.nextLayer]
      rw [ih F i hF, ih F (Nat.succ i) hF]
      exact (blend_eq_solidity_step hQ ht0 htQ (hOrderedLayer i t)).symm

theorem concrete_deCasteljau_antitone {Q : Int} (hQ : 0 < Q)
    (F : SAV.Family Int) (hOrd : SAV.Ordered F) (hAnti : SAV.Antitone F)
    (degree : Nat) :
    ∀ t t', 0 ≤ t → t ≤ Q → 0 ≤ t' → t' ≤ Q → t ≤ t' →
      solidityLayers Q degree F 0 t' ≤ solidityLayers Q degree F 0 t := by
  intro t t' ht0 htQ ht0' htQ' htt'
  rw [solidityLayers_eq_abstract hQ ht0' htQ' degree F 0 hOrd,
    solidityLayers_eq_abstract hQ ht0 htQ degree F 0 hOrd]
  exact SAV.deCasteljau_antitone (laws Q hQ) F hOrd hAnti degree t t' htt'

end SAV.ConcreteBlend
