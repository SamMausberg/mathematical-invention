import Std

/-!
# Common labels from a family of equality tests

Each index may be a different feasible total completion. Finite chains
can change completion at every step.
146.7 Common information across extensions
https://github.com/SamMausberg/mathematical-invention/blob/main/tex/continuations/compulsory-answers.tex#L174 · live:common · CommonRows.compose
-/
namespace MathematicalInvention.CommonRows

variable {I X Y Z R S T L : Type}

inductive Chain (row : I → X → R) : X → X → Prop
  | nil (x : X) : Chain row x x
  | step {x y z : X} (path : Chain row x y) (i : I) (edge : row i y = row i z) :
      Chain row x z

theorem append (row : I → X → R) {x y z : X}
    (a : Chain row x y) (b : Chain row y z) : Chain row x z := by
  induction b with
  | nil => exact a
  | step _ i eq ih => exact .step ih i eq

theorem reverse (row : I → X → R) {x y : X} (a : Chain row x y) :
    Chain row y x := by
  induction a with
  | nil => exact .nil _
  | step _ i eq ih => exact append row (.step (.nil _) i eq.symm) ih

theorem finest (row : I → X → R) (label : X → L) :
    (∀ i x y, row i x = row i y → label x = label y) ↔
    (∀ x y, Chain row x y → label x = label y) := by
  constructor
  · intro h x y path
    induction path with
    | nil => rfl
    | step _ i eq ih => exact ih.trans (h i _ _ eq)
  · exact fun h i x y eq => h x y (.step (.nil x) i eq)

theorem compose (left : I → X → R) (right : I → Y → S)
    (parent : I → Z → T) (combine : X → Y → Z)
    (stable : ∀ i x x' y y', left i x = left i x' → right i y = right i y' →
      parent i (combine x y) = parent i (combine x' y'))
    {x x' : X} {y y' : Y} (a : Chain left x x') (b : Chain right y y') :
    Chain parent (combine x y) (combine x' y') := by
  have l : Chain parent (combine x y) (combine x' y) := by
    induction a with
    | nil => exact .nil _
    | step _ i eq ih => exact .step ih i (stable i _ _ _ _ eq rfl)
  clear a
  apply append parent l
  clear l
  induction b with
  | nil => exact .nil _
  | step _ i eq ih => exact .step ih i (stable i _ _ _ _ rfl eq)

end MathematicalInvention.CommonRows
