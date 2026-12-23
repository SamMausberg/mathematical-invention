import Std

/-!
# Recovering a named operation from the rows of a table

Only the first input has fixed names. The two other alphabets
may be encoded differently in the two experiments.
115.1 A common experiment
https://github.com/SamMausberg/mathematical-invention/blob/main/tex/circuits/addition/balanced-joins.tex#L18 · balanced:repair · RowTranslations.identify
-/

namespace MathematicalInvention.RowTranslations

variable {X Y Z : Type} {o : X} {g : X → Y → Z}

structure Experiment (o : X) (g : X → Y → Z) (op : X → X → X) where
  V : X → Y
  W : X → Z
  onto : Function.Surjective V
  inj : Function.Injective W
  left : ∀ x, op o x = x
  right : ∀ x, op x o = x
  assoc : ∀ x y z, op (op x y) z = op x (op y z)
  test : ∀ x y, g x (V y) = W (op x y)

theorem compose {op : X → X → X} (e : Experiment o g op)
    (x y : X) (c d : Y) (move : g o d = g y c) :
    g (op x y) c = g x d := by
  obtain ⟨u, rfl⟩ := e.onto c
  obtain ⟨v, rfl⟩ := e.onto d
  rw [e.test, e.test, e.left] at move
  rw [e.test, e.test, e.assoc, e.inj move]

theorem identify {op alt : X → X → X} (e : Experiment o g op)
    (f : Experiment o g alt) : op = alt := by
  funext x y
  have move : g o (e.V y) = g y (e.V o) := by rw [e.test, e.test, e.left, e.right]
  have same := (compose e x y _ _ move).trans (compose f x y _ _ move).symm
  rw [e.test, e.test, e.right, e.right] at same
  exact e.inj same

end MathematicalInvention.RowTranslations
