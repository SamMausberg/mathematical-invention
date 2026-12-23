import Std

/-!
# Leaf count along monotone profiles

The first parameter is the remaining number of allowed drops in
tower order, the second bounds the profile rank, the third bounds
depth. Either both child profiles shrink or a sibling loses an order.
Swap the children freely before applying the second constructor.
161.2 Depth hierarchy
https://github.com/SamMausberg/mathematical-invention/blob/main/tex/covers/depth/tree-depth.tex#L43 · cover:tower · Growth.leaves
-/
namespace MathematicalInvention.Growth

inductive Shape : Nat → Nat → Nat → Nat → Prop where
  | leaf : Shape a h d 1
  | split : Shape a h d x → Shape a h d y → Shape a (h+1) (d+1) (x+y)
  | step : Shape (a+1) h d x → Shape a h d y → Shape (a+1) h (d+1) (x+y)

theorem leaves {a h d n : Nat} (t : Shape a h d n) :
    n ≤ 2^h * (d+1)^a := by
  induction t with
  | leaf => exact Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by omega))
  | @split a h d x y _ _ hx hy =>
    have le := Nat.mul_le_mul_left (2^h) (Nat.pow_le_pow_left (Nat.le_succ (d+1)) a)
    calc
      _ ≤ 2^h * (d+1+1)^a + 2^h * (d+1+1)^a :=
        Nat.add_le_add (Nat.le_trans hx le) (Nat.le_trans hy le)
      _ = _ := by rw [Nat.pow_succ 2 h, Nat.mul_comm (2^h) 2, Nat.mul_assoc, Nat.two_mul]
  | @step a h d x y _ _ hx hy =>
    refine Nat.le_trans (Nat.add_le_add hx hy) ?_
    rw [← Nat.mul_add, Nat.pow_succ, ← Nat.mul_succ, Nat.pow_succ]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_succ _) a))

end MathematicalInvention.Growth
