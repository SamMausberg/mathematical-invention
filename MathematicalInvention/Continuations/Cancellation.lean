import MathematicalInvention.Continuations.Boundary

/-!
# A second deck

An experiment specifies the charge it cancels and the packets it touches.
147.2 Exact information with a second deck
https://github.com/SamMausberg/mathematical-invention/blob/main/tex/continuations/second-deck.tex#L54 · packet:deck · Cancellation.classes
-/
namespace MathematicalInvention.Cancellation
open Boundary
variable {J C E : Type}

def passes (h : PacketSet J → Bool) (target : E → C) (used : E → PacketSet J)
    (c : C) (a : PacketSet J) (e : E) :=
  target e = c ∧ h (join a (used e)) = true

def dead (h : PacketSet J → Bool) (a : PacketSet J) :=
  ∀ x, h (join a x) = false

theorem classes (all : List J) (covers : ∀ j, j ∈ all)
    (h : PacketSet J → Bool) (target : E → C) (used : E → PacketSet J)
    (c d : C) (a b : PacketSet J)
    (supplyA : ∀ x, ∃ e, target e = c ∧ used e = join a x)
    (supplyB : ∀ x, ∃ e, target e = d ∧ used e = join b x) :
    (∀ e, passes h target used c a e ↔ passes h target used d b e) ↔
    (dead h a ∧ dead h b) ∨ (c = d ∧ closure h a = closure h b) := by
  have idem (v x : PacketSet J) : join v (join v x) = join v x := by
    funext j
    simp [join]
  constructor
  · intro row
    by_cases eq : c = d
    · subst d
      refine Or.inr ⟨rfl, (observable all covers h a b).mp ?_⟩
      intro x
      obtain ⟨u,hu,us⟩ := supplyA x
      obtain ⟨v,hv,vs⟩ := supplyB x
      have l := row u
      have r := row v
      simp only [passes, hu, hv, us, vs, idem, true_and] at l r
      have swap : join b (join a x) = join a (join b x) := by
        funext i
        exact propext or_left_comm
      rw [swap] at l
      exact Bool.eq_iff_iff.mpr (l.trans r)
    · left
      constructor
      · intro x
        obtain ⟨u,hu,us⟩ := supplyA x
        have t := row u
        simpa [passes, hu, us, idem, eq] using t
      · intro x
        obtain ⟨u,hu,us⟩ := supplyB x
        have t := (row u).symm
        simpa [passes, hu, us, idem, Ne.symm eq] using t
  · rintro (⟨da,db⟩ | ⟨rfl, eq⟩) e
    · simp [passes, da _, db _]
    · have agree := (observable all covers h a b).mpr eq
      unfold passes
      rw [agree (used e)]

end MathematicalInvention.Cancellation
