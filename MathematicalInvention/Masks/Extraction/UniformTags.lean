import Std

/-!
# One tag for every requested visit
237.1 A common decoder
https://github.com/SamMausberg/mathematical-invention/blob/main/tex/masks/extraction/clean-histories.tex#L3 · clean:tag · UniformTags.reusable
-/
namespace MathematicalInvention.UniformTags

variable {H S X I A T D : Type}

inductive Linked (value : H → S) (label : H → X) : X → X → Prop
  | refl (x : X) : Linked value label x x
  | step {x : X} {h k : H} : Linked value label x (label h) →
      value h = value k → Linked value label x (label k)

theorem constant (v : H → S) (x : H → X) (f : X → A)
    (decode : S → A) (correct : ∀ h, decode (v h) = f (x h))
    {a b : X} (path : Linked v x a b) : f a = f b := by
  induction path with
  | refl => rfl
  | step _ e ih => rw [ih, ← correct, e, correct]

theorem reusable [Nonempty A] (v : I → H → S) (x : I → H → A)
    (desc : H → D) (tag : D → T) :
    (∃ dec : I → S → T → A, ∀ i h, dec i (v i h) (tag (desc h)) = x i h) ↔
    (∀ i h k, v i h = v i k → x i h ≠ x i k → tag (desc h) ≠ tag (desc k)) := by
  classical
  constructor
  · rintro ⟨dec,hdec⟩ i h k hv hx ht
    exact hx (by rw [← hdec, ← hdec i k, hv, ht])
  · intro edges
    let fiber := fun i s t h => v i h = s ∧ tag (desc h) = t
    refine ⟨fun i s t => if e : ∃ h, fiber i s t h then
      x i (Classical.choose e) else Classical.choice inferInstance, ?_⟩
    intro i h
    have e : ∃ k, fiber i (v i h) (tag (desc h)) k := ⟨h,rfl,rfl⟩
    dsimp only
    rw [dif_pos e]
    have good := Classical.choose_spec e
    exact Classical.byContradiction (fun ne => edges i _ _ good.1 ne good.2)

end MathematicalInvention.UniformTags
