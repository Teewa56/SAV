import SAV.CertificateSoundness
import SAV.SwapSearch

/-!
Executable-spec bridge for the arithmetic performed in `beforeSwap`.

The predicates below are the successful-return checks and reserve assignments
of each hook branch, expressed over mathematical integers. This proves their
consequences assuming the Solidity expressions evaluate without overflow or
revert; it does not prove EVM arithmetic or callback settlement refinement.
-/

namespace SAV.HookRefinement

open SAV.CertificateSoundness
open SAV.SwapSafety

def MaxFeasibleXOutCheck (f : Int → Int) (x left k netY : Int) : Prop :=
   left ≤ x ∧ 0 ≤ k ∧ k ≤ x - left ∧
    f (x - k) ≤ f x + netY ∧
     (k = x - left ∨ f x + netY < f (x - k - 1))

def MinimalNetForYOutCheck (f : Int → Int) (x maxNet net target : Int) : Prop :=
  0 ≤ net ∧ net ≤ maxNet ∧
    f (x + net) ≤ target ∧
    (net = 0 ∨ target < f (x + net - 1))

theorem max_feasible_check_implies_quote {f : Int → Int}
    {x left k netY : Int}
    (hcheck : MaxFeasibleXOutCheck f x left k netY) :
    f (x - k) ≤ f x + netY :=
  hcheck.2.2.2.1

theorem minimal_net_check_implies_quote {f : Int → Int}
    {x maxNet net target : Int}
    (hcheck : MinimalNetForYOutCheck f x maxNet net target) :
    f (x + net) ≤ target :=
  hcheck.2.2.1

inductive AcceptedHookTransition (f : Int → Int) :
    PoolState → PoolState → Prop where
  | exactInputX (s : PoolState) (gross net output : Int)
      (hnet : 0 ≤ net) (hfee : net ≤ gross)
      (houtput : output = f s.x - f (s.x + net)) :
      AcceptedHookTransition f s
        ⟨s.x + gross, s.y - output⟩
  | exactOutputY (s : PoolState) (gross net output maxNet : Int)
      (hnet : 0 ≤ net) (hfee : net ≤ gross)
      (hcheck : MinimalNetForYOutCheck f s.x maxNet net (f s.x - output)) :
      AcceptedHookTransition f s
        ⟨s.x + gross, s.y - output⟩
  | exactInputY (s : PoolState) (gross netY xOut left : Int)
      (hnet : 0 ≤ netY) (hfee : netY ≤ gross)
      (hcheck : MaxFeasibleXOutCheck f s.x left xOut netY) :
      AcceptedHookTransition f s
        ⟨s.x - xOut, s.y + gross⟩
  | exactOutputX (s : PoolState) (gross net xOut : Int)
      (hnet : 0 ≤ net) (hfee : net ≤ gross)
      (hquote : net = f (s.x - xOut) - f s.x) :
      AcceptedHookTransition f s
        ⟨s.x - xOut, s.y + gross⟩

theorem accepted_hook_transition_is_swap_step {f : Int → Int}
    {before after : PoolState}
    (h : AcceptedHookTransition f before after) :
    SwapStep f before after := by
  cases h with
  | exactInputX gross net output hnet hfee houtput =>
      subst output
      exact SwapStep.exactInX before gross net hnet hfee
  | exactOutputY gross net output maxNet hnet hfee hcheck =>
      exact SwapStep.exactOutY before gross net output hnet hfee
        (minimal_net_check_implies_quote hcheck)
  | exactInputY gross netY xOut left hnet hfee hcheck =>
      have hquote := max_feasible_check_implies_quote hcheck
      exact SwapStep.exactInY before gross netY xOut hnet hfee
        hquote
  | exactOutputX gross net xOut hnet hfee hquote =>
      exact SwapStep.exactOutX before gross net xOut hnet hfee hquote

theorem exactInputX_from_fee_spec {f : Int → Int}
    (s : PoolState) (gross rate denominator : Nat)
    (hden : 0 < denominator) (hrate : rate < denominator) :
    AcceptedHookTransition f s
      ⟨s.x + gross,
        s.y - (f s.x - f (s.x + feeNetInt gross rate denominator))⟩ :=
  .exactInputX s gross (feeNetInt gross rate denominator)
    (f s.x - f (s.x + feeNetInt gross rate denominator))
    (feeNetInt_nonnegative gross rate denominator)
    (feeNetInt_le_gross gross rate denominator hden hrate)
    rfl

theorem exactOutputY_from_fee_spec {f : Int → Int}
    (s : PoolState) (target output rate denominator maxNet : Nat)
    (hden : 0 < denominator) (hrate : rate < denominator)
    (hcheck : MinimalNetForYOutCheck f s.x maxNet target
      (f s.x - output)) :
    AcceptedHookTransition f s
      ⟨s.x + SAV.FeeSoundness.grossForNet target rate denominator,
        s.y - output⟩ := by
  have hnet := grossForNet_feeNet_eq target rate denominator hden hrate
  have hcheck' : MinimalNetForYOutCheck f s.x maxNet
      (feeNetInt (SAV.FeeSoundness.grossForNet target rate denominator)
        rate denominator) (f s.x - output) := by
    simpa [hnet] using hcheck
  exact .exactOutputY s
    (SAV.FeeSoundness.grossForNet target rate denominator)
    (feeNetInt (SAV.FeeSoundness.grossForNet target rate denominator)
      rate denominator)
    output maxNet
    (feeNetInt_nonnegative _ _ _)
    (feeNetInt_le_gross _ _ _ hden hrate)
    hcheck'

theorem exactInputY_from_fee_spec {f : Int → Int}
    (s : PoolState) (gross xOut left rate denominator : Nat)
    (hden : 0 < denominator) (hrate : rate < denominator)
    (hcheck : MaxFeasibleXOutCheck f s.x left xOut
      (feeNetInt gross rate denominator)) :
    AcceptedHookTransition f s
      ⟨s.x - xOut, s.y + gross⟩ :=
  .exactInputY s gross (feeNetInt gross rate denominator) xOut left
    (feeNetInt_nonnegative gross rate denominator)
    (feeNetInt_le_gross gross rate denominator hden hrate)
    hcheck

theorem exactOutputX_from_fee_spec {f : Int → Int}
    (s : PoolState) (target xOut rate denominator : Nat)
    (hden : 0 < denominator) (hrate : rate < denominator)
    (hquote : (target : Int) = f (s.x - xOut) - f s.x) :
    AcceptedHookTransition f s
      ⟨s.x - xOut,
        s.y + SAV.FeeSoundness.grossForNet target rate denominator⟩ := by
  have hnet := grossForNet_feeNet_eq target rate denominator hden hrate
  have hquote' :
      feeNetInt (SAV.FeeSoundness.grossForNet target rate denominator)
        rate denominator = f (s.x - xOut) - f s.x := by
    rw [hnet]
    exact hquote
  exact .exactOutputX s
    (SAV.FeeSoundness.grossForNet target rate denominator)
    (feeNetInt (SAV.FeeSoundness.grossForNet target rate denominator)
      rate denominator)
    xOut
    (feeNetInt_nonnegative _ _ _)
    (feeNetInt_le_gross _ _ _ hden hrate)
    hquote'

theorem accepted_hook_transition_preserves_slack {f : Int → Int}
    (hf : SAV.SwapSafety.Antitone f) {before after : PoolState}
    (h : AcceptedHookTransition f before after) :
    slack f after ≥ slack f before :=
  slack_nondecreasing_step hf (accepted_hook_transition_is_swap_step h)

theorem accepted_hook_transition_respects_reserve_guard
    {f : Int → Int} {before after : PoolState}
    (_h : AcceptedHookTransition f before after)
    (hguard : f after.x ≤ after.y) :
    0 ≤ slack f after := by
  dsimp [slack]
  omega

inductive AcceptedHookWalk (f : Int → Int) : PoolState → PoolState → Prop where
  | refl (s : PoolState) : AcceptedHookWalk f s s
  | step {s t : PoolState} : AcceptedHookTransition f s t → AcceptedHookWalk f s t
  | trans {s t u : PoolState} :
      AcceptedHookWalk f s t → AcceptedHookWalk f t u → AcceptedHookWalk f s u

theorem accepted_hook_walk_is_swap_walk {f : Int → Int}
    {start finish : PoolState}
    (hwalk : AcceptedHookWalk f start finish) :
    SwapWalk f start finish := by
  induction hwalk with
  | refl s => exact SwapWalk.refl s
  | step h => exact SwapWalk.step (accepted_hook_transition_is_swap_step h)
  | trans _ _ ih₁ ih₂ => exact SwapWalk.trans ih₁ ih₂

theorem accepted_hook_walk_preserves_slack {f : Int → Int}
    (hf : SAV.SwapSafety.Antitone f) {start finish : PoolState}
    (hwalk : AcceptedHookWalk f start finish) :
    slack f finish ≥ slack f start :=
  slack_nondecreasing_walk hf (accepted_hook_walk_is_swap_walk hwalk)

end SAV.HookRefinement
