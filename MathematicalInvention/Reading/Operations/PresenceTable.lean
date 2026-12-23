import Std

/-!
# Two saturated symbols force an operation on every letter
214.1 Forced disjunction
https://github.com/SamMausberg/mathematical-invention/blob/main/tex/reading/operations/forced-disjunction.tex#L11 · price:or · Presence.update
-/
namespace MathematicalInvention.Presence

variable {X : Type} (positive : X → Bool)

def active (l : List X) := l.any positive

theorem two (state : List X → Bool) (n : Nat)
    (yes no : List X) (hy : yes.length = n) (hn : no.length = n)
    (y : active positive yes = true) (z : active positive no = false)
    (separate : ∀ a b, List.length a = n → List.length b = n →
      state a = state b → active positive a = active positive b) :
    ∃ name : Bool → Bool, (∀ i j, name i = name j → i = j) ∧
      ∀ u, List.length u = n → state u = name (active positive u) := by
  have hd : state yes ≠ state no := by
    intro h
    have := separate _ _ hy hn h
    simp [y,z] at this
  refine ⟨(fun b => if b then state yes else state no),?_,?_⟩
  · intro i j
    cases i <;> cases j <;> simp [hd, Ne.symm hd]
  · intro u hu
    have a := separate _ _ hu hy
    have b := separate _ _ hu hn
    rw [y] at a
    rw [z] at b
    cases g : state u <;> cases h : active positive u <;>
      cases e : state yes <;> cases f : state no <;> simp_all

theorem update (state : List X → Bool) (n : Nat)
    (name next : Bool → Bool) (table : Bool → X → Bool)
    (realize : ∀ b, ∃ u : List X, u.length = n ∧ active positive u = b)
    (here : ∀ u, List.length u = n → state u = name (active positive u))
    (there : ∀ u, List.length u = n+1 → state u = next (active positive u))
    (gate : ∀ u, List.length u = n → ∀ x, state (u ++ [x]) = table (state u) x)
    (b : Bool) (x : X) :
    table (name b) x = next (b || positive x) := by
  obtain ⟨u,h,rfl⟩ := realize b
  rw [← here u h, ← gate u h, there (u ++ [x]) (by simp [h])]
  simp [active]

end MathematicalInvention.Presence
