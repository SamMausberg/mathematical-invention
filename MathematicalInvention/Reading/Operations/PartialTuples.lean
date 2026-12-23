import Std

/-!
# Live entries and forced distinct saturated symbols
224.2 Different histories still consume symbols
https://github.com/SamMausberg/mathematical-invention/blob/main/tex/reading/operations/compulsory-quotients.tex#L85 · runs:tuples · Tuples.separated
-/
namespace MathematicalInvention.Tuples

variable {E V S : Type}

abbrev Tuple (E V : Type) := E → Option (Option V)

def Extends (u v : Tuple E V) : Prop :=
  ∀ e x, u e = some x → v e = some x

theorem maximal (allowed : Tuple E V → Prop) (u v : Tuple E V)
    (size : Tuple E V → Nat) (e : E) (b : V)
    (mono : ∀ x y, Extends x y → x ≠ y → size x < size y)
    (h : allowed v) (live : u e = some (some b))
    (bound : ∀ t z, allowed t → t e = some (some z) → size t ≤ size u)
    (ext : Extends u v) : u = v := by
  by_cases g : u = v
  · exact g
  · have := mono u v ext g
    have := bound v b h (ext e _ live)
    omega

theorem separated (le : E → E → Prop) (antisymm : ∀ i j, le i j → le j i → i = j)
    (t : S → Tuple E V) (i j : E) (b c : V) (s r : S)
    (left : t s i = some (some b)) (right : t r j = some (some c))
    (lo : ∀ e v, t s e = some (some v) → le i e)
    (ro : ∀ e v, t r e = some (some v) → le j e) (eq : s = r) :
    i = j ∧ b = c := by
  subst r
  have g := antisymm i j (lo j c right) (ro i b left)
  subst j
  rw [left] at right
  exact ⟨rfl, Option.some.inj (Option.some.inj right)⟩

end MathematicalInvention.Tuples
