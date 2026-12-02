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
    _ ≤ max errorLeft errorRight := by omega⟩
  · have hx' : join < x := by omega
    simp only [glueAt, hx]
    exact ⟨(hright x hx').1, calc
      approxRight x - exactRight x ≤ errorRight := (hright x hx').2
      _ ≤ max errorLeft errorRight := by omega⟩

theorem glueAt_join_left (join : Int) (left right : Int → Int) :
    glueAt join left right join = left join := by
  simp [glueAt]

theorem glueAt_join_right {join : Int} {left right : Int → Int}
    (hjoin : left join = right join) :
    right join = glueAt join left right join := by
  simp [glueAt, hjoin]

theorem antitone_glueAt_from {join lower : Int} {left right : Int → Int}
    (hleft : ∀ x y, lower ≤ x → x ≤ y → y ≤ join → left y ≤ left x)
    (hright : ∀ x y, join ≤ x → x ≤ y → right y ≤ right x)
    (hjoin : left join = right join) :
    ∀ x y, lower ≤ x → x ≤ y →
      glueAt join left right y ≤ glueAt join left right x := by
  intro x y hlo hxy
  by_cases hx : x ≤ join
  · by_cases hy : y ≤ join
    · simpa [glueAt, hx, hy] using hleft x y hlo hxy hy
    · have hleftJoin := hleft x join hlo (by omega) (by omega)
      have hrightJoin := hright join y (by omega) (by omega)
      simp [glueAt, hx, hy]
      calc
        right y ≤ right join := hrightJoin
        _ = left join := hjoin.symm
        _ ≤ left x := hleftJoin
  · have hy : ¬ y ≤ join := by omega
    have hrightXY := hright x y (by omega) hxy
    simpa [glueAt, hx, hy] using hrightXY

structure Piece where
  approximate : Int → Int
  exact : Int → Int
  errorBound : Int

inductive PiecewiseCurve where
  | single (piece : Piece)
  | join (piece : Piece) (point : Int) (tail : PiecewiseCurve)

namespace PiecewiseCurve

def approximate : PiecewiseCurve → Int → Int
  | .single piece, x => piece.approximate x
  | .join piece point tail, x =>
      glueAt point piece.approximate tail.approximate x

def exact : PiecewiseCurve → Int → Int
  | .single piece, x => piece.exact x
  | .join piece point tail, x =>
      glueAt point piece.exact tail.exact x

def maxError : PiecewiseCurve → Int
  | .single piece => piece.errorBound
  | .join piece _ tail => max piece.errorBound tail.maxError

/-- Local shape and exact endpoint matching for a suffix beginning at `lower`. -/
def AntitoneFrom : PiecewiseCurve → Int → Prop
  | .single piece, lower =>
      ∀ x y, lower ≤ x → x ≤ y → piece.approximate y ≤ piece.approximate x
  | .join piece point tail, lower =>
      lower ≤ point ∧
      (∀ x y, lower ≤ x → x ≤ y → y ≤ point →
        piece.approximate y ≤ piece.approximate x) ∧
      piece.approximate point = tail.approximate point ∧
      AntitoneFrom tail point

/-- Local error certificates for a suffix, retaining each piece's own bound. -/
def ErrorFrom : PiecewiseCurve → Int → Prop
  | .single piece, lower =>
      ∀ x, lower ≤ x →
        0 ≤ piece.approximate x - piece.exact x ∧
          piece.approximate x - piece.exact x ≤ piece.errorBound
  | .join piece point tail, lower =>
      lower ≤ point ∧
      (∀ x, lower ≤ x → x ≤ point →
        0 ≤ piece.approximate x - piece.exact x ∧
          piece.approximate x - piece.exact x ≤ piece.errorBound) ∧
      piece.approximate point = tail.approximate point ∧
      piece.exact point = tail.exact point ∧
      ErrorFrom tail point

def AntitoneWhole : PiecewiseCurve → Prop
  | .single piece => SAV.SwapSafety.Antitone piece.approximate
  | .join piece point tail =>
      (∀ x y, x ≤ y → y ≤ point →
        piece.approximate y ≤ piece.approximate x) ∧
      piece.approximate point = tail.approximate point ∧
      AntitoneFrom tail point

def ErrorWhole (curve : PiecewiseCurve) : Prop :=
  match curve with
  | .single piece =>
      ∀ x, 0 ≤ piece.approximate x - piece.exact x ∧
        piece.approximate x - piece.exact x ≤ piece.errorBound
  | .join piece point tail =>
      (∀ x, x ≤ point →
        0 ≤ piece.approximate x - piece.exact x ∧
          piece.approximate x - piece.exact x ≤ piece.errorBound) ∧
      piece.approximate point = tail.approximate point ∧
      piece.exact point = tail.exact point ∧
      ErrorFrom tail point

theorem antitone_approximate_from {curve : PiecewiseCurve} {lower : Int}
    (hvalid : AntitoneFrom curve lower) :
    ∀ x y, lower ≤ x → x ≤ y →
      curve.approximate y ≤ curve.approximate x := by
  induction curve generalizing lower with
  | single piece =>
      exact hvalid
  | join piece point tail ih =>
      rcases hvalid with ⟨hlower, hleft, hjoin, htail⟩
      exact antitone_glueAt_from hleft
        (ih htail) hjoin

theorem antitone_approximate {curve : PiecewiseCurve}
    (hvalid : AntitoneWhole curve) :
    SAV.SwapSafety.Antitone curve.approximate := by
  induction curve with
  | single piece =>
      exact hvalid
  | join piece point tail ih =>
      rcases hvalid with ⟨hleft, hjoin, htail⟩
      intro x y hxy
      exact antitone_glueAt hleft
        (antitone_approximate_from htail) hjoin hxy

theorem error_from {curve : PiecewiseCurve} {lower : Int}
    (hvalid : ErrorFrom curve lower) :
    ∀ x, lower ≤ x →
      0 ≤ curve.approximate x - curve.exact x ∧
        curve.approximate x - curve.exact x ≤ curve.maxError := by
  induction curve generalizing lower with
  | single piece =>
      simpa only [ErrorFrom, maxError, approximate, exact] using hvalid
  | join piece point tail ih =>
      rcases hvalid with ⟨hlower, hleft, happJoin, hexactJoin, htail⟩
      intro x hx
      by_cases hxp : x ≤ point
      · rcases hleft x hx hxp with ⟨hlo, hhi⟩
        constructor
        · change 0 ≤ glueAt point piece.approximate tail.approximate x -
            glueAt point piece.exact tail.exact x
          simpa only [glueAt, ite_eq_left hxp] using hlo
        · calc
            glueAt point piece.approximate tail.approximate x -
                glueAt point piece.exact tail.exact x =
                piece.approximate x - piece.exact x := by
                  simp only [glueAt, ite_eq_left hxp]
            _ ≤ piece.errorBound := hhi
            _ ≤ max piece.errorBound tail.maxError := by omega
      · have htailBound := ih htail x (by omega)
        rcases htailBound with ⟨hlo, hhi⟩
        constructor
        · change 0 ≤ glueAt point piece.approximate tail.approximate x -
            glueAt point piece.exact tail.exact x
          simpa only [glueAt, ite_eq_right hxp] using hlo
        · calc
            glueAt point piece.approximate tail.approximate x -
                glueAt point piece.exact tail.exact x =
                tail.approximate x - tail.exact x := by
                  simp only [glueAt, ite_eq_right hxp]
            _ ≤ tail.maxError := hhi
            _ ≤ max piece.errorBound tail.maxError := by omega

theorem error_whole {curve : PiecewiseCurve}
    (hvalid : ErrorWhole curve) :
    ∀ x, 0 ≤ curve.approximate x - curve.exact x ∧
      curve.approximate x - curve.exact x ≤ curve.maxError := by
  induction curve with
  | single piece =>
      simpa only [ErrorWhole, maxError, approximate, exact] using hvalid
  | join piece point tail ih =>
      rcases hvalid with ⟨hleft, happJoin, hexactJoin, htail⟩
      intro x
      by_cases hxp : x ≤ point
      · rcases hleft x hxp with ⟨hlo, hhi⟩
        constructor
        · change 0 ≤ glueAt point piece.approximate tail.approximate x -
            glueAt point piece.exact tail.exact x
          simpa only [glueAt, ite_eq_left hxp] using hlo
        · calc
            glueAt point piece.approximate tail.approximate x -
                glueAt point piece.exact tail.exact x =
                piece.approximate x - piece.exact x := by
                  simp only [glueAt, ite_eq_left hxp]
            _ ≤ piece.errorBound := hhi
            _ ≤ max piece.errorBound tail.maxError := by omega
      · have htailBound := error_from htail x (by omega)
        rcases htailBound with ⟨hlo, hhi⟩
        constructor
        · change 0 ≤ glueAt point piece.approximate tail.approximate x -
            glueAt point piece.exact tail.exact x
          simpa only [glueAt, ite_eq_right hxp] using hlo
        · calc
            glueAt point piece.approximate tail.approximate x -
                glueAt point piece.exact tail.exact x =
                tail.approximate x - tail.exact x := by
                  simp only [glueAt, ite_eq_right hxp]
            _ ≤ tail.maxError := hhi
            _ ≤ max piece.errorBound tail.maxError := by omega

end PiecewiseCurve

end SAV.Piecewise
