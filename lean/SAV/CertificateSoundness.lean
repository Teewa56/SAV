import SAV.ConcreteBlend
import SAV.SwapSafety
import SAV.RealBernstein
import SAV.FeeSoundness

/-!
Spec-level soundness for the per-piece conditions checked by `BernsteinCert`
and the constructor's terminal-control and precision checks. Controls are
represented by an integer function with a zero tail. The arithmetic facts
assume EVM checked operations and full-precision product comparisons return
normally; this is not a bit-level proof of Solidity source refinement.
-/

namespace SAV.CertificateSoundness

structure AcceptedPiece where
  degree : Nat
  left : Int
  right : Int
  width : Int
  widthExponent : Nat
  parameterBits : Nat
  parameterDenominator : Int
  parameterScale : Int
  requireConvex : Bool
  controls : Nat → Int
  degreePositive : 0 < degree
  leftNonnegative : 0 ≤ left
  rightFitsUint256 : right < 2 ^ 256
  endpointsOrdered : left < right
  widthMatchesEndpoints : right - left = width
  widthPowerOfTwo : width = (2 : Int) ^ widthExponent
  parameterBitsBounded : parameterBits ≤ 254
  parameterBitsSufficient : widthExponent ≤ parameterBits
  denominatorIsPowerOfTwo :
    parameterDenominator = (2 : Int) ^ parameterBits
  strictDrops : ∀ i, i < degree → controls (i + 1) < controls i
  convexDrops : requireConvex = true → ∀ i, i + 1 < degree →
    controls (i + 1) - controls (i + 2) ≤ controls i - controls (i + 1)
  lastControlPositive : 0 < controls degree
  zeroPadded : ∀ i, degree < i → controls i = 0
  controlsFitInt256 : ∀ i, i ≤ degree →
    -(2 ^ 255) ≤ controls i ∧ controls i < 2 ^ 255
  dropsFitPositiveDifference : ∀ i, i < degree →
    controls i - controls (i + 1) ≤ 2 ^ 255 - 1
  scaledDropsFitUint256 : ∀ i, i < degree →
    (degree : Int) * (controls i - controls (i + 1)) ≤ 2 ^ 256 - 1
  widthPositive : 0 < width
  denominatorPositive : 0 < parameterDenominator
  scaleNonnegative : 0 ≤ parameterScale
  scaleMatchesPrecision :
    parameterScale = (2 : Int) ^ (parameterBits - widthExponent)
  scaleMatchesWidth : width * parameterScale = parameterDenominator
  lowerSlopeNumerator : Int
  lowerSlopeDenominator : Int
  upperSlopeNumerator : Int
  upperSlopeDenominator : Int
  lowerDenominatorPositive : 0 < lowerSlopeDenominator
  lowerNumeratorPositive : 0 < lowerSlopeNumerator
  upperDenominatorPositive : 0 < upperSlopeDenominator
  slopeInputsFitUint256 :
    0 ≤ lowerSlopeNumerator ∧ lowerSlopeNumerator < 2 ^ 256 ∧
    0 ≤ lowerSlopeDenominator ∧ lowerSlopeDenominator < 2 ^ 256 ∧
    0 ≤ upperSlopeNumerator ∧ upperSlopeNumerator < 2 ^ 256 ∧
    0 ≤ upperSlopeDenominator ∧ upperSlopeDenominator < 2 ^ 256
  slopeBoundsOrdered :
    lowerSlopeNumerator * upperSlopeDenominator ≤
      upperSlopeNumerator * lowerSlopeDenominator
  lowerCrossProducts : ∀ i, i < degree →
    lowerSlopeNumerator * width ≤
      (degree : Int) * (controls i - controls (i + 1)) *
        lowerSlopeDenominator
  upperCrossProducts : ∀ i, i < degree →
    (degree : Int) * (controls i - controls (i + 1)) *
        upperSlopeDenominator ≤
    upperSlopeNumerator * width

def controlsFamily (controls : Nat → Int) : SAV.Family Int :=
  fun i _ => controls i

theorem accepted_controls_ordered (piece : AcceptedPiece) :
    SAV.Ordered (controlsFamily piece.controls) := by
  intro i t
  by_cases hlt : i < piece.degree
  · have h := piece.strictDrops i hlt
    change piece.controls (Nat.succ i) ≤ piece.controls i
    have h' : piece.controls (Nat.succ i) < piece.controls i := by
      simpa [Nat.succ_eq_add_one] using h
    omega
  · by_cases heq : i = piece.degree
    · subst i
      have hpos : 0 < piece.controls piece.degree := piece.lastControlPositive
      have hnext : piece.controls (piece.degree + 1) = 0 :=
        piece.zeroPadded (piece.degree + 1) (by omega)
      change piece.controls (piece.degree + 1) ≤ piece.controls piece.degree
      rw [hnext]
      omega
    · have htail : piece.degree < i := by omega
      have hleft := piece.zeroPadded i htail
      have hright := piece.zeroPadded (i + 1) (by omega)
      change piece.controls (Nat.succ i) ≤ piece.controls i
      rw [hleft, hright]

theorem accepted_controls_antitone_parameter (piece : AcceptedPiece) :
    SAV.Antitone (controlsFamily piece.controls) := by
  intro i t t' htt'
  simp [controlsFamily]

theorem accepted_slope_bounds (piece : AcceptedPiece) (i : Nat)
    (hi : i < piece.degree) :
    (piece.lowerSlopeNumerator : ℝ) / (piece.lowerSlopeDenominator : ℝ) ≤
        (piece.degree : ℝ) *
          ((piece.controls i - piece.controls (i + 1) : Int) : ℝ) /
          (piece.width : ℝ) ∧
      (piece.degree : ℝ) *
          ((piece.controls i - piece.controls (i + 1) : Int) : ℝ) /
          (piece.width : ℝ) ≤
        (piece.upperSlopeNumerator : ℝ) / (piece.upperSlopeDenominator : ℝ) := by
  have hlower : piece.lowerSlopeNumerator * piece.width ≤
      (piece.degree : Int) * (piece.controls i - piece.controls (i + 1)) *
        piece.lowerSlopeDenominator := piece.lowerCrossProducts i hi
  have hupper : (piece.degree : Int) *
      (piece.controls i - piece.controls (i + 1)) *
        piece.upperSlopeDenominator ≤
      piece.upperSlopeNumerator * piece.width :=
    piece.upperCrossProducts i hi
  have hwidth : 0 < (piece.width : ℝ) := by exact_mod_cast piece.widthPositive
  have hlowerDen : 0 < (piece.lowerSlopeDenominator : ℝ) := by
    exact_mod_cast piece.lowerDenominatorPositive
  have hupperDen : 0 < (piece.upperSlopeDenominator : ℝ) := by
    exact_mod_cast piece.upperDenominatorPositive
  have hlowerR :
      (piece.lowerSlopeNumerator : ℝ) * (piece.width : ℝ) ≤
        (piece.degree : ℝ) *
          ((piece.controls i - piece.controls (i + 1) : Int) : ℝ) *
          (piece.lowerSlopeDenominator : ℝ) := by
    exact_mod_cast hlower
  have hupperR :
      (piece.degree : ℝ) *
          ((piece.controls i - piece.controls (i + 1) : Int) : ℝ) *
          (piece.upperSlopeDenominator : ℝ) ≤
        (piece.upperSlopeNumerator : ℝ) * (piece.width : ℝ) := by
    exact_mod_cast hupper
  constructor
  · apply (div_le_div_iff₀ hlowerDen hwidth).2
    nlinarith
  · apply (div_le_div_iff₀ hwidth hupperDen).2
    nlinarith

def sampledCurve (piece : AcceptedPiece) (x : Int) : Int :=
  SAV.ConcreteBlend.solidityLayers piece.parameterDenominator piece.degree
    (controlsFamily piece.controls) 0
    (SAV.ConcreteBlend.clamp piece.width x * piece.parameterScale)

theorem accepted_sampled_curve_antitone (piece : AcceptedPiece) :
    SAV.SwapSafety.Antitone (sampledCurve piece) := by
  have hQ := piece.denominatorPositive
  have hcurve := SAV.ConcreteBlend.concrete_deCasteljau_antitone hQ
    (controlsFamily piece.controls)
    (accepted_controls_ordered piece)
    (accepted_controls_antitone_parameter piece)
    piece.degree
  intro x y hxy
  have hx0 := SAV.ConcreteBlend.clamp_nonneg
    (Q := piece.width) (t := x) piece.widthPositive
  have hxW := SAV.ConcreteBlend.clamp_le
    (Q := piece.width) (t := x) piece.widthPositive
  have hy0 := SAV.ConcreteBlend.clamp_nonneg
    (Q := piece.width) (t := y) piece.widthPositive
  have hyW := SAV.ConcreteBlend.clamp_le
    (Q := piece.width) (t := y) piece.widthPositive
  have hxyClamp := SAV.ConcreteBlend.clamp_mono
    (Q := piece.width) (t := x) (t' := y) piece.widthPositive hxy
  have hxt0 : 0 ≤ SAV.ConcreteBlend.clamp piece.width x * piece.parameterScale :=
    mul_nonneg hx0 piece.scaleNonnegative
  have hyt0 : 0 ≤ SAV.ConcreteBlend.clamp piece.width y * piece.parameterScale :=
    mul_nonneg hy0 piece.scaleNonnegative
  have hxtQ :
      SAV.ConcreteBlend.clamp piece.width x * piece.parameterScale ≤
        piece.parameterDenominator := by
    rw [← piece.scaleMatchesWidth]
    exact Int.mul_le_mul_of_nonneg_right hxW piece.scaleNonnegative
  have hytQ :
      SAV.ConcreteBlend.clamp piece.width y * piece.parameterScale ≤
        piece.parameterDenominator := by
    rw [← piece.scaleMatchesWidth]
    exact Int.mul_le_mul_of_nonneg_right hyW piece.scaleNonnegative
  have hxyParam :
      SAV.ConcreteBlend.clamp piece.width x * piece.parameterScale ≤
        SAV.ConcreteBlend.clamp piece.width y * piece.parameterScale :=
    Int.mul_le_mul_of_nonneg_right hxyClamp piece.scaleNonnegative
  exact hcurve
    (SAV.ConcreteBlend.clamp piece.width x * piece.parameterScale)
    (SAV.ConcreteBlend.clamp piece.width y * piece.parameterScale)
    hxt0 hxtQ hyt0 hytQ hxyParam

structure RetainedFee where
  gross : Int
  net : Int
  fee : Int
  netNonnegative : 0 ≤ net
  feeNonnegative : 0 ≤ fee
  retained : gross = net + fee

theorem retained_fee_net_le_gross (quote : RetainedFee) :
    quote.net ≤ quote.gross := by
  have hretained := quote.retained
  have hfee := quote.feeNonnegative
  omega

def feeQuote (gross rate denominator : Nat)
    (hden : 0 < denominator) (hrate : rate < denominator) : RetainedFee where
  gross := gross
  net := SAV.FeeSoundness.net gross rate denominator
  fee := SAV.FeeSoundness.fee gross rate denominator
  netNonnegative := Int.natCast_nonneg _
  feeNonnegative := Int.natCast_nonneg _
  retained := by
    have h := SAV.FeeSoundness.net_add_fee_eq_gross
      gross rate denominator hden hrate
    exact_mod_cast h.symm

theorem fee_quote_satisfies_transition_premise (gross rate denominator : Nat)
    (hden : 0 < denominator) (hrate : rate < denominator) :
    (SAV.FeeSoundness.net gross rate denominator : Int) ≤ gross := by
  have h := SAV.FeeSoundness.net_le_gross gross rate denominator hden hrate
  exact_mod_cast h

def feeNetInt (gross rate denominator : Nat) : Int :=
  SAV.FeeSoundness.net gross rate denominator

theorem feeNetInt_nonnegative (gross rate denominator : Nat) :
    0 ≤ feeNetInt gross rate denominator :=
  Int.natCast_nonneg _

theorem feeNetInt_le_gross (gross rate denominator : Nat)
    (hden : 0 < denominator) (hrate : rate < denominator) :
    feeNetInt gross rate denominator ≤ gross := by
  exact fee_quote_satisfies_transition_premise gross rate denominator hden hrate

theorem grossForNet_feeNet_eq (target rate denominator : Nat)
    (_hden : 0 < denominator) (hrate : rate < denominator) :
    feeNetInt (SAV.FeeSoundness.grossForNet target rate denominator)
        rate denominator = target := by
  by_cases htarget : target = 0
  · subst target
    simp [feeNetInt, SAV.FeeSoundness.net, SAV.FeeSoundness.fee,
      SAV.FeeSoundness.grossForNet]
  · have h := SAV.FeeSoundness.net_grossForNet_eq_target target rate denominator
      (Nat.pos_of_ne_zero htarget) hrate
    change (SAV.FeeSoundness.net
      (SAV.FeeSoundness.grossForNet target rate denominator) rate denominator : Int) =
        target
    exact_mod_cast h

theorem exactInX_fee_branch_preserves_slack
    (piece : AcceptedPiece) (s : SAV.SwapSafety.PoolState)
    (gross rate denominator : Nat)
    (hden : 0 < denominator) (hrate : rate < denominator) :
    SAV.SwapSafety.slack (sampledCurve piece)
        ⟨s.x + gross,
          s.y - (sampledCurve piece s.x -
            sampledCurve piece (s.x + feeNetInt gross rate denominator))⟩ ≥
      SAV.SwapSafety.slack (sampledCurve piece) s := by
  exact SAV.SwapSafety.exactInX_slack (accepted_sampled_curve_antitone piece)
    s gross
    (feeNetInt gross rate denominator)
    (feeNetInt_nonnegative gross rate denominator)
    (feeNetInt_le_gross gross rate denominator hden hrate)

theorem exactOutY_fee_branch_preserves_slack
    (piece : AcceptedPiece) (s : SAV.SwapSafety.PoolState)
    (target output rate denominator : Nat)
    (hden : 0 < denominator) (hrate : rate < denominator)
    (hquote : sampledCurve piece (s.x + target) ≤
      sampledCurve piece s.x - output) :
    SAV.SwapSafety.slack (sampledCurve piece)
        ⟨s.x + SAV.FeeSoundness.grossForNet target rate denominator,
          s.y - output⟩ ≥
      SAV.SwapSafety.slack (sampledCurve piece) s := by
  have hnet := grossForNet_feeNet_eq target rate denominator hden hrate
  have hquote' :
      sampledCurve piece
          (s.x + feeNetInt
            (SAV.FeeSoundness.grossForNet target rate denominator) rate denominator) ≤
        sampledCurve piece s.x - output := by
    rw [hnet]
    exact hquote
  exact SAV.SwapSafety.exactOutY_slack (accepted_sampled_curve_antitone piece) s
    (SAV.FeeSoundness.grossForNet target rate denominator)
    (feeNetInt (SAV.FeeSoundness.grossForNet target rate denominator) rate denominator)
    output
    (feeNetInt_nonnegative _ _ _)
    (feeNetInt_le_gross _ _ _ hden hrate)
    hquote'

theorem exactInY_fee_branch_preserves_slack
    (piece : AcceptedPiece) (s : SAV.SwapSafety.PoolState)
    (gross netOutput rate denominator : Nat)
    (hden : 0 < denominator) (hrate : rate < denominator)
    (hfeasible : sampledCurve piece (s.x - netOutput) ≤
      sampledCurve piece s.x + feeNetInt gross rate denominator) :
    SAV.SwapSafety.slack (sampledCurve piece)
        ⟨s.x - netOutput, s.y + gross⟩ ≥
      SAV.SwapSafety.slack (sampledCurve piece) s := by
  exact SAV.SwapSafety.exactInY_slack (sampledCurve piece) s gross
    (feeNetInt gross rate denominator) netOutput
    (feeNetInt_nonnegative gross rate denominator)
    (feeNetInt_le_gross gross rate denominator hden hrate)
    hfeasible

theorem exactOutX_fee_branch_preserves_slack
    (piece : AcceptedPiece) (s : SAV.SwapSafety.PoolState)
    (target xOutput rate denominator : Nat)
    (hden : 0 < denominator) (hrate : rate < denominator)
    (hquote : (target : Int) =
      sampledCurve piece (s.x - xOutput) - sampledCurve piece s.x) :
    SAV.SwapSafety.slack (sampledCurve piece)
        ⟨s.x - xOutput,
          s.y + SAV.FeeSoundness.grossForNet target rate denominator⟩ ≥
      SAV.SwapSafety.slack (sampledCurve piece) s := by
  have hnet := grossForNet_feeNet_eq target rate denominator hden hrate
  have hquote' :
      feeNetInt (SAV.FeeSoundness.grossForNet target rate denominator) rate denominator =
        sampledCurve piece (s.x - xOutput) - sampledCurve piece s.x := by
    rw [hnet]
    exact hquote
  exact SAV.SwapSafety.exactOutX_slack (sampledCurve piece) s
    (SAV.FeeSoundness.grossForNet target rate denominator)
    (feeNetInt (SAV.FeeSoundness.grossForNet target rate denominator) rate denominator)
    xOutput
    (feeNetInt_nonnegative _ _ _)
    (feeNetInt_le_gross _ _ _ hden hrate)
    hquote'

theorem exactInX_branch_preserves_slack
    (piece : AcceptedPiece) (s : SAV.SwapSafety.PoolState)
    (gross net : Int) (hnet : 0 ≤ net) (hfee : net ≤ gross) :
    SAV.SwapSafety.slack (sampledCurve piece)
        ⟨s.x + gross,
          s.y - (sampledCurve piece s.x -
            sampledCurve piece (s.x + net))⟩ ≥
      SAV.SwapSafety.slack (sampledCurve piece) s :=
  SAV.SwapSafety.exactInX_slack (accepted_sampled_curve_antitone piece)
    s gross net hnet hfee

theorem exactOutY_branch_preserves_slack
    (piece : AcceptedPiece) (s : SAV.SwapSafety.PoolState)
    (gross net output : Int) (hnet : 0 ≤ net) (hfee : net ≤ gross)
    (hquote : sampledCurve piece (s.x + net) ≤
      sampledCurve piece s.x - output) :
    SAV.SwapSafety.slack (sampledCurve piece)
        ⟨s.x + gross, s.y - output⟩ ≥
      SAV.SwapSafety.slack (sampledCurve piece) s :=
  SAV.SwapSafety.exactOutY_slack (accepted_sampled_curve_antitone piece)
    s gross net output hnet hfee hquote

theorem exactInY_branch_preserves_slack
    (piece : AcceptedPiece) (s : SAV.SwapSafety.PoolState)
    (gross net xOut : Int) (hnet : 0 ≤ net) (hfee : net ≤ gross)
    (hquote : sampledCurve piece (s.x - xOut) ≤
      sampledCurve piece s.x + net) :
    SAV.SwapSafety.slack (sampledCurve piece)
        ⟨s.x - xOut, s.y + gross⟩ ≥
      SAV.SwapSafety.slack (sampledCurve piece) s :=
  SAV.SwapSafety.exactInY_slack (sampledCurve piece)
    s gross net xOut hnet hfee hquote

theorem exactOutX_branch_preserves_slack
    (piece : AcceptedPiece) (s : SAV.SwapSafety.PoolState)
    (gross net xOut : Int) (hnet : 0 ≤ net) (hfee : net ≤ gross)
    (hquote : net = sampledCurve piece (s.x - xOut) -
      sampledCurve piece s.x) :
    SAV.SwapSafety.slack (sampledCurve piece)
        ⟨s.x - xOut, s.y + gross⟩ ≥
      SAV.SwapSafety.slack (sampledCurve piece) s :=
  SAV.SwapSafety.exactOutX_slack (sampledCurve piece)
    s gross net xOut hnet hfee hquote

theorem accepted_piece_swap_walk_preserves_slack
    (piece : AcceptedPiece) {start finish : SAV.SwapSafety.PoolState}
    (walk : SAV.SwapSafety.SwapWalk (sampledCurve piece) start finish) :
    SAV.SwapSafety.slack (sampledCurve piece) finish ≥
      SAV.SwapSafety.slack (sampledCurve piece) start :=
  SAV.SwapSafety.slack_nondecreasing_walk
    (accepted_sampled_curve_antitone piece) walk

end SAV.CertificateSoundness
