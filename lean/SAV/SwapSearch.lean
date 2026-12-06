import Lean.Elab.Tactic.Omega

/-
Loop invariants and midpoint arithmetic for the two inverse searches in
`CertifiedCurveHook`. These Nat-level results do not model EVM overflow or the
curve evaluator.
-/

namespace SAV.SwapSearch

def MaxSearchInvariant (feasible : Nat → Prop) (cap lo hi : Nat) : Prop :=
  lo ≤ hi ∧ hi ≤ cap ∧ feasible lo ∧ (hi < cap → ¬ feasible (hi + 1))

theorem maxSearch_initial {feasible : Nat → Prop} {cap : Nat}
    (hfeasible : feasible 0) :
    MaxSearchInvariant feasible cap 0 cap := by
  exact ⟨by omega, by omega, hfeasible, by omega⟩

def maxMidpoint (lo hi : Nat) : Nat :=
  lo + (hi - lo) / 2 + (hi - lo) % 2

theorem maxMidpoint_eq_ceiling_formula (lo hi : Nat) :
    maxMidpoint lo hi = lo + (hi - lo + 1) / 2 := by
  dsimp [maxMidpoint]
  omega

theorem maxMidpoint_intermediates_bounded {lo hi : Nat} (h : lo ≤ hi) :
    lo + (hi - lo) / 2 ≤ hi ∧
      maxMidpoint lo hi ≤ hi := by
  dsimp [maxMidpoint]
  omega

theorem maxMidpoint_bounds {lo hi : Nat} (h : lo < hi) :
    lo < maxMidpoint lo hi ∧ maxMidpoint lo hi ≤ hi := by
  dsimp [maxMidpoint]
  omega

theorem maxMidpoint_progress {lo hi : Nat} (h : lo < hi) :
    hi - maxMidpoint lo hi < hi - lo := by
  have hb := maxMidpoint_bounds h
  omega

theorem maxMidpoint_decrement_safe {lo hi : Nat} (h : lo < hi) :
    0 < maxMidpoint lo hi ∧
      maxMidpoint lo hi - 1 + 1 = maxMidpoint lo hi := by
  have hb := maxMidpoint_bounds h
  omega

def MaxSearchStep (feasible : Nat → Prop) (lo hi lo' hi' : Nat) : Prop :=
  lo < hi ∧
    ((feasible (maxMidpoint lo hi) ∧
        lo' = maxMidpoint lo hi ∧ hi' = hi) ∨
      (¬ feasible (maxMidpoint lo hi) ∧
        lo' = lo ∧ hi' = maxMidpoint lo hi - 1))

theorem maxSearchStep_preservesInvariant {feasible : Nat → Prop}
    {cap lo hi lo' hi' : Nat}
    (hinv : MaxSearchInvariant feasible cap lo hi)
    (hstep : MaxSearchStep feasible lo hi lo' hi') :
    MaxSearchInvariant feasible cap lo' hi' := by
  rcases hinv with ⟨hle, hcap, hlo, hhi⟩
  rcases hstep with ⟨hloop, hbranch⟩
  rcases hbranch with ⟨hmid, hloEq, hhiEq⟩ | ⟨hmid, hloEq, hhiEq⟩
  · rw [hloEq, hhiEq]
    have hb := maxMidpoint_bounds hloop
    exact ⟨by omega, hcap, hmid, hhi⟩
  · rw [hloEq, hhiEq]
    rcases maxMidpoint_bounds hloop with ⟨hloMid, hmidHi⟩
    refine ⟨by omega, by omega, hlo, ?_⟩
    intro _
    have hnext : maxMidpoint lo hi - 1 + 1 = maxMidpoint lo hi := by omega
    rw [hnext]
    exact hmid

theorem maxSearchStep_decreases_width {feasible : Nat → Prop}
    {lo hi lo' hi' : Nat}
    (hstep : MaxSearchStep feasible lo hi lo' hi') :
    hi' - lo' < hi - lo := by
  rcases hstep with ⟨hloop, hbranch⟩
  rcases hbranch with ⟨_, hloEq, hhiEq⟩ | ⟨_, hloEq, hhiEq⟩
  · rw [hloEq, hhiEq]
    have hb := maxMidpoint_bounds hloop
    omega
  · rw [hloEq, hhiEq]
    have hb := maxMidpoint_bounds hloop
    omega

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

theorem minSearch_initial {feasible : Nat → Prop} {cap : Nat}
    (hfeasible : feasible cap) :
    MinSearchInvariant feasible 0 cap := by
  exact ⟨by omega, hfeasible, by omega⟩

def minMidpoint (lo hi : Nat) : Nat :=
  lo + (hi - lo) / 2

theorem minMidpoint_bounds {lo hi : Nat} (h : lo < hi) :
    lo ≤ minMidpoint lo hi ∧ minMidpoint lo hi < hi := by
  dsimp [minMidpoint]
  omega

theorem minMidpoint_progress {lo hi : Nat} (h : lo < hi) :
    minMidpoint lo hi - lo < hi - lo := by
  have hb := minMidpoint_bounds h
  omega

theorem minMidpoint_increment_safe {lo hi : Nat} (h : lo < hi) :
    minMidpoint lo hi + 1 ≤ hi := by
  have hb := minMidpoint_bounds h
  omega

def MinSearchStep (feasible : Nat → Prop) (lo hi lo' hi' : Nat) : Prop :=
  lo < hi ∧
    ((feasible (minMidpoint lo hi) ∧
        lo' = lo ∧ hi' = minMidpoint lo hi) ∨
      (¬ feasible (minMidpoint lo hi) ∧
        lo' = minMidpoint lo hi + 1 ∧ hi' = hi))

theorem minSearchStep_preservesInvariant {feasible : Nat → Prop}
    {lo hi lo' hi' : Nat}
    (hinv : MinSearchInvariant feasible lo hi)
    (hstep : MinSearchStep feasible lo hi lo' hi') :
    MinSearchInvariant feasible lo' hi' := by
  rcases hinv with ⟨hle, hhi, hlo⟩
  rcases hstep with ⟨hloop, hbranch⟩
  rcases hbranch with ⟨hmid, hloEq, hhiEq⟩ | ⟨hmid, hloEq, hhiEq⟩
  · rw [hloEq, hhiEq]
    have hb := minMidpoint_bounds hloop
    exact ⟨by omega, hmid, hlo⟩
  · rw [hloEq, hhiEq]
    have hb := minMidpoint_bounds hloop
    refine ⟨by omega, hhi, ?_⟩
    intro _
    have hprev : minMidpoint lo hi + 1 - 1 = minMidpoint lo hi := by omega
    rw [hprev]
    exact hmid

theorem minSearchStep_decreases_width {feasible : Nat → Prop}
    {lo hi lo' hi' : Nat}
    (hstep : MinSearchStep feasible lo hi lo' hi') :
    hi' - lo' < hi - lo := by
  rcases hstep with ⟨hloop, hbranch⟩
  rcases hbranch with ⟨_, hloEq, hhiEq⟩ | ⟨_, hloEq, hhiEq⟩
  · rw [hloEq, hhiEq]
    have hb := minMidpoint_bounds hloop
    omega
  · rw [hloEq, hhiEq]
    have hb := minMidpoint_bounds hloop
    omega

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
