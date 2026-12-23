import Std

/-!
# Capacity with at most two incomparable branches

The depth index starts at physical depth two. The children may be
ordered locally with the less constrained one first.
177.1 Two levels of branching
https://github.com/SamMausberg/mathematical-invention/blob/main/tex/covers/depth/three-group-capacity.tex#L3 · cap:three · Branches.polynomial
-/
namespace MathematicalInvention.Branches

inductive Free : Nat → Nat → Prop where
  | base : n ≤ 4 → Free 0 n
  | step : Free d x → y ≤ 3 → Free (d+1) (x+y)

inductive Chain : Nat → Nat → Prop where
  | base : n ≤ 4 → Chain 0 n
  | step : Chain d x → Free d y → Chain (d+1) (x+y)

inductive Two : Nat → Nat → Prop where
  | base : n ≤ 4 → Two 0 n
  | step : Two d x → Free d y → Two (d+1) (x+y)
  | fork : Chain d x → Chain d y → Two (d+1) (x+y)

def cap (d : Nat) := 3 * (d*d) + 5*d + 8

theorem next (d : Nat) : cap (d+1) = cap d + 2 * (4 + 3*d) := by
  simp only [cap, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
  omega

theorem freeBound (t : Free d n) : n ≤ 4 + 3*d := by
  induction t <;> omega

theorem chainBound (t : Chain d n) : 2*n ≤ cap d := by
  induction t with
  | base h => unfold cap; omega
  | step _ f ih => rw [next]; have := freeBound f; omega

def limit : Nat → Nat
  | 0 => 4
  | d+1 => cap d

theorem capacity (t : Two d n) : n ≤ limit d := by
  induction t with
  | base h => exact h
  | fork l r =>
    have := chainBound l
    have := chainBound r
    rw [limit]
    omega
  | @step d x y _ f ih =>
    have := freeBound f
    rw [limit]
    cases d with
    | zero => simp only [limit, cap] at *; omega
    | succ d => rw [next]; rw [limit] at ih; omega

theorem polynomial (t : Two (d+1) n) :
    n + 13*(d+3) ≤ 3*((d+3)*(d+3)) + 20 := by
  have h := capacity t
  simp only [limit, cap, Nat.mul_add, Nat.add_mul] at h ⊢
  rw [Nat.mul_comm d 3]
  omega

end MathematicalInvention.Branches
