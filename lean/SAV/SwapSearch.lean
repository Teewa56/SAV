import Lean.Elab.Tactic.Omega

/-!
Loop invariants for the two monotone inverse searches in
`CertifiedCurveHook`.

The step relations use the successful midpoint branch and its strict progress
bounds. They prove the postconditions of a completed search, independently of
EVM arithmetic; the source-level refinement of midpoint expressions remains
separate.
-/

namespace SAV.SwapSearch

def MaxSearchInvariant (feasible : Nat → Prop) (cap lo hi : Nat) : Prop :=
  lo ≤ hi ∧ hi ≤ cap ∧ feasible lo ∧ (hi < cap → ¬ feasible (hi + 1))

def MaxSearchStep (feasible : Nat → Prop) (lo hi lo' hi' : Nat) : Prop :=
  ∃ mid, lo < mid ∧ mid ≤ hi ∧
    ((feasible mid ∧ lo' = mid ∧ hi' = hi) ∨
      (¬ feasible mid ∧ lo' = lo ∧ hi' = mid - 1))

theorem maxSearchStep_preservesInvariant {feasible : Nat → Prop}
    {cap lo hi lo' hi' : Nat}
    (hinv : MaxSearchInvariant feasible cap lo hi)
    (hstep : MaxSearchStep feasible lo hi lo' hi') :
    MaxSearchInvariant feasible cap lo' hi' := by
  rcases hinv with ⟨hle, hcap, hlo, hhi⟩
  rcases hstep with ⟨mid, hloMid, hmidHi, hbranch⟩
  rcases hbranch with ⟨hmid, hloEq, hhiEq⟩ | ⟨hmid, hloEq, hhiEq⟩
  · refine ⟨by omega, ?_, ?_, ?_⟩
    · rw [hhiEq]
      exact hcap
    · rw [hloEq]
      exact hmid
    · intro hbelowCap
      have hhiBelow : hi < cap := by simpa [hhiEq] using hbelowCap
      simpa [hhiEq] using hhi hhiBelow
  · refine ⟨by omega, by omega, ?_, ?_⟩
    · rw [hloEq]
      exact hlo
    · intro _
      have hnext : hi' + 1 = mid := by rw [hhiEq]; omega
      rw [hnext]
      exact hmid

theorem maxSearch_terminal_is_maximal {feasible : Nat → Prop}
    {cap lo hi : Nat}
    (hinv : MaxSearchInvariant feasible cap lo hi) (hterminal : lo = hi) :
    feasible lo ∧ (lo = cap ∨ ¬ feasible (lo + 1)) := by
  rcases hinv with ⟨_, hcap, hlo, hhi⟩
  constructor
  · exact hlo
  · by_cases hcap : lo = cap
    · exact Or.inl hcap
    · right
      have hnot : ¬ feasible (hi + 1) := hhi (by omega)
      simpa [hterminal] using hnot

def MinSearchInvariant (feasible : Nat → Prop) (lo hi : Nat) : Prop :=
  lo ≤ hi ∧ feasible hi ∧ (0 < lo → ¬ feasible (lo - 1))

def MinSearchStep (feasible : Nat → Prop) (lo hi lo' hi' : Nat) : Prop :=
  ∃ mid, lo ≤ mid ∧ mid < hi ∧
    ((feasible mid ∧ lo' = lo ∧ hi' = mid) ∨
      (¬ feasible mid ∧ lo' = mid + 1 ∧ hi' = hi))

theorem minSearchStep_preservesInvariant {feasible : Nat → Prop}
    {lo hi lo' hi' : Nat}
    (hinv : MinSearchInvariant feasible lo hi)
    (hstep : MinSearchStep feasible lo hi lo' hi') :
    MinSearchInvariant feasible lo' hi' := by
  rcases hinv with ⟨hle, hhi, hlo⟩
  rcases hstep with ⟨mid, hloMid, hmidHi, hbranch⟩
  rcases hbranch with ⟨hmid, hloEq, hhiEq⟩ | ⟨hmid, hloEq, hhiEq⟩
  · refine ⟨by omega, ?_, ?_⟩
    rw [hhiEq]
    · exact hmid
    · simpa [hloEq] using hlo
  · refine ⟨by omega, ?_, ?_⟩
    · rw [hhiEq]
      exact hhi
    · intro hpositive
      have hprev : lo' - 1 = mid := by rw [hloEq]; omega
      rw [hprev]
      exact hmid

theorem minSearch_terminal_is_minimal {feasible : Nat → Prop}
    {lo hi : Nat}
    (hinv : MinSearchInvariant feasible lo hi) (hterminal : lo = hi) :
    feasible hi ∧ (lo = 0 ∨ ¬ feasible (lo - 1)) := by
  rcases hinv with ⟨_, hhi, hlo⟩
  constructor
  · exact hhi
  · by_cases hzero : lo = 0
    · exact Or.inl hzero
    · right
      apply hlo
      omega

end SAV.SwapSearch
