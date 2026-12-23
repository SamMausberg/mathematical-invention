import Std

/-!
# Two responsive cells of a Boolean table

At a responsive cell, flipping either argument changes the output.
113.2 Two responsive cells
https://github.com/SamMausberg/mathematical-invention/blob/main/tex/circuits/stability/noisy-evidence.tex#L44 · evidence:cells · TwoCells.alternating
-/

namespace MathematicalInvention.TwoCells

def responsive (f : Bool → Bool → Bool) (a b : Bool) :=
  f (!a) b ≠ f a b ∧ f a (!b) ≠ f a b

private def tab (p q r s x y : Bool) := if x then (if y then s else r) else (if y then q else p)

theorem alternating (f : Bool → Bool → Bool) (a b c d : Bool)
    (one : responsive f a b) (two : responsive f c d) (diff : (a, b) ≠ (c, d)) :
    ∀ x y, f x y = (x ^^ y ^^ f false false) := by
  have finite : ∀ p q r s : Bool,
      let g := tab p q r s
      ∀ a b c d : Bool, g (!a) b ≠ g a b → g a (!b) ≠ g a b →
        g (!c) d ≠ g c d → g c (!d) ≠ g c d → (a,b) ≠ (c,d) →
        ∀ x y, g x y = (x ^^ y ^^ p) := by decide +kernel
  have expand : tab (f false false) (f false true) (f true false) (f true true) = f := by
    funext x y
    cases x <;> cases y <;> rfl
  have e := finite (f false false) (f false true) (f true false) (f true true)
  dsimp only at e
  rw [expand] at e
  exact e a b c d one.1 one.2 two.1 two.2 diff

end MathematicalInvention.TwoCells
