import SAV.BernsteinPolynomial

/-!
Integer state-transition proofs for the four swap modes. This is a mathematical
model of the reserve updates: it assumes the quote/feasibility inequalities
computed by the hook and proves that each accepted transition preserves or
increases slack. Fee rounding is abstracted to `net ≤ gross`, the only fee fact
used by these solvency arguments.
-/

namespace SAV.SwapSafety

structure PoolState where
  x : Int
  y : Int
  deriving Repr

def slack (f : Int → Int) (s : PoolState) : Int := s.y - f s.x

def Antitone (f : Int → Int) : Prop :=
  ∀ ⦃x y : Int⦄, x ≤ y → f y ≤ f x

theorem exactInX_slack {f : Int → Int} (hf : Antitone f)
    (s : PoolState) (gross net : Int)
    (_hnet : 0 ≤ net) (hfee : net ≤ gross) :
    slack f ⟨s.x + gross, s.y - (f s.x - f (s.x + net))⟩ ≥ slack f s := by
  have hcurve : f (s.x + gross) ≤ f (s.x + net) := by
    apply hf
    omega
  dsimp [slack]
  omega

theorem exactOutY_slack {f : Int → Int} (hf : Antitone f)
    (s : PoolState) (gross net output : Int)
    (_hnet : 0 ≤ net) (hfee : net ≤ gross)
    (hquote : f (s.x + net) ≤ f s.x - output) :
    slack f ⟨s.x + gross, s.y - output⟩ ≥ slack f s := by
  have hcurve : f (s.x + gross) ≤ f (s.x + net) := by
    apply hf
    omega
  dsimp [slack]
  omega

theorem exactInY_slack (f : Int → Int) (s : PoolState)
    (gross net xOut : Int)
    (_hnet : 0 ≤ net) (hfee : net ≤ gross)
    (hfeasible : f (s.x - xOut) ≤ f s.x + net) :
    slack f ⟨s.x - xOut, s.y + gross⟩ ≥ slack f s := by
  dsimp [slack]
  omega

theorem exactOutX_slack (f : Int → Int) (s : PoolState)
    (gross net xOut : Int)
    (_hnet : 0 ≤ net) (hfee : net ≤ gross)
    (hquote : net = f (s.x - xOut) - f s.x) :
    slack f ⟨s.x - xOut, s.y + gross⟩ ≥ slack f s := by
  dsimp [slack]
  omega

inductive SwapStep (f : Int → Int) : PoolState → PoolState → Prop where
  | exactInX (s : PoolState) (gross net : Int)
      (hnet : 0 ≤ net) (hfee : net ≤ gross) :
      SwapStep f s ⟨s.x + gross, s.y - (f s.x - f (s.x + net))⟩
  | exactOutY (s : PoolState) (gross net output : Int)
      (hnet : 0 ≤ net) (hfee : net ≤ gross)
      (hquote : f (s.x + net) ≤ f s.x - output) :
      SwapStep f s ⟨s.x + gross, s.y - output⟩
  | exactInY (s : PoolState) (gross net xOut : Int)
      (hnet : 0 ≤ net) (hfee : net ≤ gross)
      (hfeasible : f (s.x - xOut) ≤ f s.x + net) :
      SwapStep f s ⟨s.x - xOut, s.y + gross⟩
  | exactOutX (s : PoolState) (gross net xOut : Int)
      (hnet : 0 ≤ net) (hfee : net ≤ gross)
      (hquote : net = f (s.x - xOut) - f s.x) :
      SwapStep f s ⟨s.x - xOut, s.y + gross⟩

theorem slack_nondecreasing_step {f : Int → Int} (hf : Antitone f)
    {before after : PoolState} (hstep : SwapStep f before after) :
    slack f after ≥ slack f before := by
  cases hstep with
  | exactInX gross net hnet hfee =>
      exact exactInX_slack hf before gross net hnet hfee
  | exactOutY gross net output hnet hfee hquote =>
      exact exactOutY_slack hf before gross net output hnet hfee hquote
  | exactInY gross net xOut hnet hfee hfeasible =>
      exact exactInY_slack f before gross net xOut hnet hfee hfeasible
  | exactOutX gross net xOut hnet hfee hquote =>
      exact exactOutX_slack f before gross net xOut hnet hfee hquote

inductive SwapWalk (f : Int → Int) : PoolState → PoolState → Prop where
  | refl (s : PoolState) : SwapWalk f s s
  | step {s t : PoolState} : SwapStep f s t → SwapWalk f s t
  | trans {s t u : PoolState} : SwapWalk f s t → SwapWalk f t u → SwapWalk f s u

theorem slack_nondecreasing_walk {f : Int → Int} (hf : Antitone f)
    {start finish : PoolState} (hwalk : SwapWalk f start finish) :
    slack f finish ≥ slack f start := by
  induction hwalk with
  | refl s => omega
  | step hstep => exact slack_nondecreasing_step hf hstep
  | trans _ _ ih₁ ih₂ => omega

end SAV.SwapSafety
