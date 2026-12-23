import MathematicalInvention.Circuits.Prediction.FixedMessages

/-!
# Four observations of a gate with one original input

The two palette additions may have different origins. A change of
labels on the other input and the output need only satisfy the four
equations in the statement.
105.6 Three-color sums
https://github.com/SamMausberg/mathematical-invention/blob/main/tex/circuits/stability/stable-addition.tex#L483 · stability:identify · TripleSums.four
-/

namespace MathematicalInvention.TripleSums

open MatchingTables FixedMessages

variable {C : Type} {o p : C} {add op : C → C → C}

theorem paired (g : BooleanLaw p op) (a b x y : C)
    (eq : op a x = op b y) : op a b = op x y := by
  have h : x = op a (op b y) := by rw [← eq, cancel g]
  rw [h, g.assoc, g.assoc b y y, g.square, g.unit]

theorem four (h : BooleanLaw o add) (g : BooleanLaw p op) (B D : C → C)
    (a b c y : C)
    (a₁ : D (add a y) = op a (B y))
    (a₂ : D (add b (add y (add a b))) = op b (B (add y (add a b))))
    (a₃ : D (add c y) = op c (B y))
    (a₄ : D (add (add c (add a b)) (add y (add a b))) =
        op (add c (add a b)) (B (add y (add a b)))) :
    add (add a b) c = op (op a b) c := by
  have e (x u z : C) : add (add x z) (add u z) = add x u := by
    rw [h.assoc, h.comm u z, cancel h]
  have d : add b (add y (add a b)) = add a y := by
    rw [h.comm y, h.comm a b, h.assoc b a y, cancel h]
  rw [d] at a₂
  rw [e] at a₄
  have ab := paired g _ _ _ _ (a₁.symm.trans a₂)
  have cd := paired g _ _ _ _ (a₃.symm.trans a₄)
  rw [h.comm, g.comm _ c, ab, ← cd, cancel g]

end MathematicalInvention.TripleSums
