import Std

/-!
# Three normalized sections on overlapping blocks
243.2 Overlapping blocks
https://github.com/SamMausberg/mathematical-invention/blob/main/tex/reversible/cuts/optimal-records.tex#L66 · cuts:overlap · OverlapLaw.overlap
-/

namespace MathematicalInvention.OverlapLaw

variable {A : Type}

theorem overlap (e : A) (u v w : A → A → A)
    (uL : ∀ a, u e a = a) (vR : ∀ a, v a e = a)
    (wL : ∀ a, w e a = a) (wR : ∀ a, w a e = a)
    (h : ∀ a b c, w (u a b) c = w a (v b c))
    (left : ∀ a, ∃ b, w b a = e) (right : ∀ a, ∃ b, w a b = e) :
    u = w ∧ v = w ∧ (∀ a b c, w (w a b) c = w a (w b c)) ∧
      ∀ a, ∃ b, w b a = e ∧ w a b = e := by
  have l : u = w := by
    funext a b
    have t := h a b e
    rwa [vR, wR] at t
  have r : v = w := by
    funext b c
    have t := h e b c
    rw [uL, wL] at t
    exact t.symm
  subst u v
  refine ⟨rfl, rfl, h, fun a => ?_⟩
  obtain ⟨b, f⟩ := left a
  obtain ⟨c, g⟩ := right a
  have q := h b a c
  rw [f, g, wL, wR] at q
  exact ⟨b, f, q ▸ g⟩

theorem thirdPair (e : A) (w : A → A → A)
    (l : ∀ a, w e a = a) (r : ∀ a, w a e = a)
    (block : ∀ a c x z, w a c = w x z → ∀ b, w (w a b) c = w (w x b) z) :
    ∀ b c, w b c = w c b := by
  intro b c
  have h := block e c c e ((l c).trans (r c).symm) b
  rwa [l, r] at h

end MathematicalInvention.OverlapLaw
