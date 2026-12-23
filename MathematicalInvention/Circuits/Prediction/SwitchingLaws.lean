import Std

/-!
# Incompatible translations in a single table

A neutral column and two different outcomes of the same word obstruct
a reading even in a left-cancellative semigroup, provided the second
letter is a right multiple of the neutral column's name.
104.1 Two outcomes of a word
https://github.com/SamMausberg/mathematical-invention/blob/main/tex/circuits/prediction/incompatible-laws.tex#L3 · width:word · SwitchingLaws.collision
-/

namespace MathematicalInvention.SwitchingLaws

theorem collision {S C G : Type} (step : S → C → S) (mul : G → G → G)
    (assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z))
    (cancel : ∀ x y z, mul x y = mul x z → y = z)
    (A B : S → G) (name : C → G)
    (table : ∀ s x, B (step s x) = mul (A s) (name x))
    (o a b c d : C) (neutral : ∀ s, step s o = s)
    (k : G) (factor : name b = mul (name o) k)
    (s t : S) (first : step (step s a) b = step s c)
    (second : step (step t a) b = step t d) : name c = name d := by
  have word (u : S) (x : C) (eq : step (step u a) b = step u x) :
      name x = mul (name a) k := by
    apply cancel (A u)
    rw [← table, ← eq, table, factor, ← assoc, ← table, neutral, table, assoc]
  exact (word s c first).trans (word t d second).symm

end MathematicalInvention.SwitchingLaws
