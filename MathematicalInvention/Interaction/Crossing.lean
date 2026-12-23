import Std

/-!
# Coincidences in a crossed fiber
167.3 Obstruction to abelian reports
https://github.com/SamMausberg/mathematical-invention/blob/main/tex/interaction/balanced-permutations.tex#L116 · inter:abelian · Crossing.switch
-/
namespace MathematicalInvention.Crossing

variable {S X : Type}

theorem switch (add : S → S → S)
    (comm : ∀ x y, add x y = add y x)
    (assoc : ∀ x y z, add (add x y) z = add x (add y z))
    (cancel : ∀ x y z, add x z = add y z → x = y)
    (p q : X → S) (diag : ∀ i j, add (p i) (q i) = add (p j) (q j))
    (i j u v : X) (eq : add (p i) (q j) = add (p u) (q v)) :
    add (p i) (q u) = add (p j) (q v) := by
  have exchange (a b c d : S) :
      add (add a b) (add c d) = add (add a d) (add c b) := by
    rw [assoc, comm b (add c d), assoc c, comm d b,
        ← assoc c, comm (add c b) d, ← assoc]
  apply cancel _ _ (add (p u) (q u))
  calc
    _ = add (add (p i) (q u)) (add (p j) (q j)) := by rw [diag j u]
    _ = add (add (p i) (q j)) (add (p j) (q u)) := exchange _ _ _ _
    _ = add (add (p j) (q u)) (add (p u) (q v)) := by rw [eq, comm]
    _ = _ := exchange _ _ _ _

theorem commuting (mul : S → S → S) (inv : S → S)
    (rc : ∀ x y, mul (mul x (inv y)) y = x)
    (lc : ∀ x y, mul x (mul (inv x) y) = y)
    (j u v : S) (a : inv j = mul u (inv v)) (b : inv u = mul j (inv v)) :
    mul j u = v ∧ mul u j = v := by
  have e : mul (inv j) v = u := by rw [a, rc]
  have f : mul (inv u) v = j := by rw [b, rc]
  exact ⟨by rw [← e, lc], by rw [← f, lc]⟩

end MathematicalInvention.Crossing
