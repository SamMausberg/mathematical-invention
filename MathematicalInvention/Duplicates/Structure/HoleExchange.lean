import Std

/-!
# Propagating a sum encoding through overlapping backgrounds

An edge means that two partial assignments can be used together.
Every right filling varies through its alphabet. A common left
assignment therefore identifies two right encodings on all totals.
120.1 Changing the background
https://github.com/SamMausberg/mathematical-invention/blob/main/tex/duplicates/structure/minimum-trees.tex#L8 · dup:background · HoleExchange.encoding
-/

namespace MathematicalInvention.HoleExchange

variable {A D G X Y : Type}

inductive Linked (ok : A → D → Prop) (d : D) : D → Prop where
  | start : Linked ok d d
  | step {i j a} : Linked ok d i → ok a i → ok a j → Linked ok d j

theorem encoding (ok : A → D → Prop) (g : X → Y → G)
    (u : A → X) (v : D → G → Y) (row : A → G → G)
    (full : ∀ d, Function.Surjective (v d))
    (cancel : ∀ a, Function.Injective (row a))
    (test : ∀ a d, ok a d → ∀ t, g (u a) (v d t) = row a t)
    (base : D) (available : ∀ d, ∃ a, ok a d)
    (connected : ∀ d, Linked ok base d) :
    ∃ enc : G → Y, Function.Injective enc ∧ Function.Surjective enc ∧
      (∀ d, v d = enc) ∧ ∀ a d, ok a d → ∀ t, g (u a) (enc t) = row a t := by
  have unique (d : D) : v d = v base := by
    induction connected d with
    | start => rfl
    | @step i j a _ hi hj ih =>
      rw [← ih]
      funext t
      obtain ⟨s, hs⟩ := full i (v j t)
      have eq := test a i hi s
      rw [hs, test a j hj] at eq
      exact ((congrArg (v i) (cancel a eq)).trans hs).symm
  obtain ⟨a, ha⟩ := available base
  refine ⟨v base, ?_, full base, unique, ?_⟩
  · intro s t eq
    apply cancel a
    rw [← test a base ha, ← test a base ha, eq]
  · intro b d h t
    rw [← unique d, test b d h]

end MathematicalInvention.HoleExchange
