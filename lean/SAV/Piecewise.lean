import SAV.SwapSafety

/-!
Two-piece gluing lemmas for the piecewise corollary. They isolate the facts
needed when each certificate piece has already been verified: local
antitonicity, agreement at the shared endpoint, and a per-piece error bound.
-/

namespace SAV.Piecewise

def glueAt (join : Int) (left right : Int → Int) (x : Int) : Int :=
  if x ≤ join then left x else right x

theorem antitone_glueAt {join : Int} {left right : Int → Int}
    (hleft : ∀ x y, x ≤ y → y ≤ join → left y ≤ left x)
    (hright : ∀ x y, join ≤ x → x ≤ y → right y ≤ right x)
    (hjoin : left join = right join) :
    SAV.SwapSafety.Antitone (glueAt join left right) := by
  intro x y hxy
  by_cases hx : x ≤ join
  · by_cases hy : y ≤ join
    · simpa [glueAt, hx, hy] using hleft x y hxy hy
    · have hleftJoin := hleft x join hx (by omega)
      have hrightJoin := hright join y (by omega) (by omega)
      simp [glueAt, hx, hy]
      calc
        right y ≤ right join := hrightJoin
        _ = left join := hjoin.symm
        _ ≤ left x := hleftJoin
  · have hy : ¬ y ≤ join := by
      intro hy
      omega
    have hrightXY := hright x y (by omega) hxy
    simpa [glueAt, hx, hy] using hrightXY

theorem error_le_max_glueAt {join : Int}
    {approxLeft exactLeft approxRight exactRight : Int → Int}
    {errorLeft errorRight : Int}
    (hleft : ∀ x, x ≤ join →
      0 ≤ approxLeft x - exactLeft x ∧ approxLeft x - exactLeft x ≤ errorLeft)
    (hright : ∀ x, join < x →
      0 ≤ approxRight x - exactRight x ∧ approxRight x - exactRight x ≤ errorRight) :
    ∀ x, 0 ≤ glueAt join approxLeft approxRight x -
      glueAt join exactLeft exactRight x ∧
      glueAt join approxLeft approxRight x -
        glueAt join exactLeft exactRight x ≤ max errorLeft errorRight := by
  intro x
  by_cases hx : x ≤ join
  · simp only [glueAt, hx]
    exact ⟨(hleft x hx).1, calc
      approxLeft x - exactLeft x ≤ errorLeft := (hleft x hx).2
      _ ≤ max errorLeft errorRight := le_max_left errorLeft errorRight⟩
  · have hx' : join < x := by omega
    simp only [glueAt, hx]
    exact ⟨(hright x hx').1, calc
      approxRight x - exactRight x ≤ errorRight := (hright x hx').2
      _ ≤ max errorLeft errorRight := le_max_right errorLeft errorRight⟩

theorem glueAt_join_left (join : Int) (left right : Int → Int) :
    glueAt join left right join = left join := by
  simp [glueAt]

theorem glueAt_join_right {join : Int} {left right : Int → Int}
    (hjoin : left join = right join) :
    right join = glueAt join left right join := by
  simp [glueAt, hjoin]

end SAV.Piecewise
