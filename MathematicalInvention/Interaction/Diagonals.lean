import Std

/-!
# Restriction to diagonal indices on a transcript
166.3 The diagonal budget
https://github.com/SamMausberg/mathematical-invention/blob/main/tex/interaction/separate-reports.tex#L70 · inter:join · Diagonals.square
-/
namespace MathematicalInvention.Diagonals

variable {X S A B : Type}

theorem square (g : X → X → S) (read : S → X)
    (idem : ∀ x, read (g x x) = x)
    (comm : ∀ x y, read (g x y) = read (g y x))
    (a : X → A) (b : X → B)
    (reports : ∀ i j k l, g i j = g k l ↔ a i = a k ∧ b j = b l)
    (i j k l : X) : g i j = g k l ↔ i = k ∧ j = l := by
  have row (u v : X) (h : a u = a v) : u = v := by
    have h₁ := (reports u u v u).mpr ⟨h,rfl⟩
    have h₂ := (reports u v v v).mpr ⟨h,rfl⟩
    rw [← idem u, h₁, comm v u, h₂, idem v]
  have col (u v : X) (h : b u = b v) : u = v := by
    have h₁ := (reports u u u v).mpr ⟨rfl,h⟩
    have h₂ := (reports v u v v).mpr ⟨rfl,h⟩
    rw [← idem u, h₁, comm u v, h₂, idem v]
  exact ⟨fun h => let r := (reports i j k l).mp h
                  ⟨row i k r.1, col j l r.2⟩,
         fun ⟨e,f⟩ => by rw [e,f]⟩

theorem repeated (g : X → X → S) (read : S → X)
    (idem : ∀ x, read (g x x) = x)
    (comm : ∀ x y, read (g x y) = read (g y x))
    (a : X → A) (b : X → B)
    (reports : ∀ i j k l, g i j = g k l ↔ a i = a k ∧ b j = b l)
    (sat : ∀ u v, read u = read v → u = v) (x y : X) : x = y :=
  ((square g read idem comm a b reports x y y x).mp (sat _ _ (comm x y))).1

end MathematicalInvention.Diagonals
