import MathematicalInvention.Circuits.Prediction.FixedMessages

/-!
# A binary join with one translated port

Two tests on the axes determine the complete response as soon as
one of the three changes of coordinates is a translation.
106.4 One translation
https://github.com/SamMausberg/mathematical-invention/blob/main/tex/circuits/stability/legal-examples.tex#L106 · examples:translations · TranslatedJoin.complete
-/

namespace MathematicalInvention.TranslatedJoin

open MatchingTables FixedMessages

variable {C : Type} {o : C} {add : C → C → C}

def shift (add : C → C → C) (U : C → C) := ∃ t, ∀ x, U x = add x t

theorem complete (h : BooleanLaw o add) (U V W : C → C) (c : C)
    (left : ∀ x, W (add (U x) (V o)) = add x c)
    (right : ∀ y, W (add (U o) (V y)) = add y c)
    (one : shift add U ∨ shift add V ∨ shift add W) :
    ∀ x y, W (add (U x) (V y)) = add (add x y) c := by
  have un (x : C) : add o x = x := by rw [h.comm, h.unit]
  have out : shift add W := by
    rcases one with ⟨t, e⟩ | ⟨t, e⟩ | s
    · refine ⟨add (add t (V o)) c, fun z => ?_⟩
      have a := left (add (add t (V o)) z)
      rw [e, h.assoc _ t, h.comm (add t (V o)) z, h.assoc, h.square, h.unit] at a
      rw [a, h.assoc]
    · refine ⟨add (add (U o) t) c, fun z => ?_⟩
      have a := right (add (add (U o) t) z)
      rw [e, h.comm (U o) (add _ t), h.assoc _ t, h.comm t (U o),
          h.comm (add (U o) t) z, h.assoc, h.square, h.unit] at a
      rw [a, h.assoc]
    · exact s
  obtain ⟨t, wt⟩ := out
  have move (x a b : C) (e : W (add a b) = add x c) :
      add a b = add x (add c t) := by
    rw [wt] at e
    rw [← h.assoc, ← e, h.assoc, h.square, h.unit]
  have u (x : C) : U x = add x (U o) := by
    have a := move x _ _ (left x)
    have b := move o _ _ (left o)
    rw [un] at b
    rw [← b, ← h.assoc] at a
    have r := congrArg (add (V o)) a
    rw [h.comm (U x), h.comm (add x (U o)), cancel h, cancel h] at r
    exact r
  intro x y
  rw [u, h.assoc, wt, h.assoc, ← wt, right, h.assoc]

end MathematicalInvention.TranslatedJoin
