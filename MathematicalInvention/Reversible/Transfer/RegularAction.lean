import Std

/-!
# Fixed rows and evaluation of symmetries
245.3 A test for arbitrary distinct cuts
https://github.com/SamMausberg/mathematical-invention/blob/main/tex/reversible/transfer/latin-partitions.tex#L72 · transfer:regular · RegularAction.uniqueShift
-/

namespace MathematicalInvention.RegularAction

variable {A B S : Type} (M : A → B → S)

def Symmetry (u : A → A) :=
  ∀ x y z w, M x y = M z w → M (u x) y = M (u z) w

theorem free (onto : ∀ x s, ∃ y, M x y = s)
    (sep : ∀ y x z, M x y = M z y → x = z) (w : B)
    {u v : A → A} (hu : Symmetry M u) (hv : Symmetry M v)
    (a : A) (e : u a = v a) : u = v := by
  funext x
  obtain ⟨y, h⟩ := onto a (M x w)
  apply sep w
  exact (hu a y x w h).symm.trans (by rw [e]; exact hv a y x w h)

theorem uniqueShift (onto : ∀ x s, ∃ y, M x y = s)
    (sep : ∀ y x z, M x y = M z y → x = z) (w : B)
    (acts : (A → A) → Prop) (pres : ∀ u, acts u → Symmetry M u)
    (a : A) (trans : ∀ x, ∃ u, acts u ∧ u a = x) (x : A) :
    ∃ u, acts u ∧ u a = x ∧ ∀ v, acts v → v a = x → v = u := by
  obtain ⟨u, h, t⟩ := trans x
  exact ⟨u, h, t, fun v j k => free M onto sep w (pres v j) (pres u h) a (k.trans t.symm)⟩

end MathematicalInvention.RegularAction
