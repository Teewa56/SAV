import Init.Data.Order.Classes

/-
The layer-by-layer order argument for Lemma M.

This file isolates the induction used by the README. `BlendLaws` records the
two facts needed of one directed-rounded de Casteljau step: monotonicity in its
two control values, and monotonicity in the parameter when the left control
value is at least the right one. The integer evaluator must still discharge
these laws for its concrete ceil-div recurrence.
-/

namespace SAV

structure BlendLaws (α : Type) [LE α] [Std.IsPreorder α] where
  blend : α → α → α → α
  monotone_values : ∀ t x y x' y',
    x ≤ x' → y ≤ y' → blend t x y ≤ blend t x' y'
  antitone_parameter : ∀ t t' x y,
    t ≤ t' → y ≤ x → blend t' x y ≤ blend t x y

abbrev Family (α : Type) := Nat → α → α

def Ordered {α : Type} [LE α] [Std.IsPreorder α] (F : Family α) : Prop :=
  ∀ i t, F (Nat.succ i) t ≤ F i t

def Antitone {α : Type} [LE α] [Std.IsPreorder α] (F : Family α) : Prop :=
  ∀ i t t', t ≤ t' → F i t' ≤ F i t

def nextLayer {α : Type} [LE α] [Std.IsPreorder α] (laws : BlendLaws α)
    (F : Family α) : Family α :=
  fun i t => laws.blend t (F i t) (F (Nat.succ i) t)

theorem nextLayer_ordered {α : Type} [LE α] [Std.IsPreorder α] (laws : BlendLaws α)
    (F : Family α) (hF : Ordered F) : Ordered (nextLayer laws F) := by
  intro i t
  apply laws.monotone_values t (F (Nat.succ i) t) (F (Nat.succ (Nat.succ i)) t)
      (F i t) (F (Nat.succ i) t)
  · exact hF i t
  · exact hF (Nat.succ i) t

theorem nextLayer_antitone {α : Type} [LE α] [Std.IsPreorder α] (laws : BlendLaws α)
    (F : Family α) (hOrd : Ordered F) (hAnti : Antitone F) :
    Antitone (nextLayer laws F) := by
  intro i t t' ht
  calc
    laws.blend t' (F i t') (F (Nat.succ i) t') ≤
        laws.blend t' (F i t) (F (Nat.succ i) t) :=
      laws.monotone_values t' (F i t') (F (Nat.succ i) t') (F i t)
        (F (Nat.succ i) t) (hAnti i t t' ht) (hAnti (Nat.succ i) t t' ht)
    _ ≤ laws.blend t (F i t) (F (Nat.succ i) t) :=
      laws.antitone_parameter t t' (F i t) (F (Nat.succ i) t) ht (hOrd i t)

def layers {α : Type} [LE α] [Std.IsPreorder α] (laws : BlendLaws α) :
    Nat → Family α → Family α
  | 0, F => F
  | n + 1, F => nextLayer laws (layers laws n F)

theorem layers_ordered {α : Type} [LE α] [Std.IsPreorder α] (laws : BlendLaws α) :
    ∀ n F, Ordered F → Ordered (layers laws n F) := by
  intro n
  induction n with
  | zero =>
      intro F hF
      exact hF
  | succ n ih =>
      intro F hF
      exact nextLayer_ordered laws (layers laws n F) (ih F hF)

theorem layers_antitone {α : Type} [LE α] [Std.IsPreorder α] (laws : BlendLaws α) :
    ∀ n F, Ordered F → Antitone F → Antitone (layers laws n F) := by
  intro n
  induction n with
  | zero =>
      intro F _ hAnti
      exact hAnti
  | succ n ih =>
      intro F hOrd hAnti
      have hOrd' : Ordered (layers laws n F) := layers_ordered laws n F hOrd
      have hAnti' : Antitone (layers laws n F) := ih F hOrd hAnti
      exact nextLayer_antitone laws (layers laws n F) hOrd' hAnti'

theorem deCasteljau_antitone {α : Type} [LE α] [Std.IsPreorder α] (laws : BlendLaws α)
    (F : Family α) (hOrd : Ordered F) (hAnti : Antitone F) (degree : Nat) :
    ∀ t t', t ≤ t' → layers laws degree F 0 t' ≤ layers laws degree F 0 t := by
  intro t t' ht
  exact (@layers_antitone α _ _ laws degree F hOrd hAnti) 0 t t' ht

end SAV
