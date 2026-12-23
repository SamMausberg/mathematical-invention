import Std

/-!
# Successive approximations in nested subspaces

The estimate uses two sizes on an additive group. At each level a
comparison of the sizes is required only on the subspace at that level.
80.1 Successive approximations
https://github.com/SamMausberg/mathematical-invention/blob/main/tex/routing/sections/graph-approximation.tex#L11 · separators:chain · Multiscale.chain
80.3 Dyadic sum
https://github.com/SamMausberg/mathematical-invention/blob/main/tex/routing/sections/graph-approximation.tex#L73 · separators:sum · Multiscale.geometric
-/

open Std Lean.Grind Lean.Grind.AddCommMonoid Lean.Grind.AddCommGroup

namespace MathematicalInvention.Multiscale

variable {R E : Type} [CommRing R] [LE R] [LT R] [IsLinearOrder R]
    [LawfulOrderLT R] [OrderedRing R] [AddCommGroup E]

def increments (a M : Nat → R) : Nat → R
  | 0 => 0
  | n+1 => increments a M n + M (n+1) * (a n + a (n+1))

/-- Use the final approximant as the target. The initial term q(v 0)
is kept separate so that a trivial first subspace costs nothing. -/
theorem chain (n : Nat) (x : E) (v : Nat → E) (D : Nat → E → Prop)
    (p q : E → R) (a M : Nat → R)
    (sub : ∀ i, i < n → ∀ y z, D (i+1) y → D i z → D (i+1) (y-z))
    (member : ∀ i, i ≤ n → D i (v i))
    (last : v n = x)
    (approx : ∀ i, i ≤ n → p (x - v i) ≤ a i)
    (pos : ∀ i, i ≤ n → 0 ≤ M i)
    (localBound : ∀ i, i ≤ n → ∀ y, D i y → q y ≤ M i * p y)
    (pt : ∀ y z, p (y-z) ≤ p y + p z)
    (qt : ∀ y z, q (y+z) ≤ q y + q z) :
    q x ≤ q (v 0) + increments a M n := by
  have step (i : Nat) (hi : i < n) :
      q (v (i+1)) ≤ q (v i) + M (i+1)*(a i+a (i+1)) := by
    have le : i ≤ n := by omega
    have mem := sub i hi _ _ (member _ hi) (member _ le)
    have e := pt (x-v i) (x-v (i+1))
    have cancel : (x-v i) - (x-v (i+1)) = v (i+1) - v i := by
      simp only [sub_eq_add_neg, neg_add, neg_neg, add_assoc, add_comm, add_left_comm]
      rw [← add_assoc, add_neg_cancel, zero_add]
    rw [cancel] at e
    have b := approx i le
    have c := approx (i+1) hi
    have d := OrderedRing.mul_nonneg (pos _ hi)
      (show 0 ≤ a i + a (i+1) - p (v (i+1)-v i) by grind)
    have f := localBound _ hi _ mem
    have g := qt (v (i+1)-v i) (v i)
    rw [sub_add_cancel] at g
    grind
  have estimate (i : Nat) (hi : i ≤ n) : q (v i) ≤ q (v 0)+increments a M i := by
    induction i with
    | zero => rw [increments, add_zero]; exact le_refl _
    | succ i ih =>
      have a₁ := ih (by omega)
      have a₂ := step i hi
      rw [increments]
      grind
  have h := estimate n (Nat.le_refl _)
  rw [last] at h
  exact h

/-- Integer numerator for the partial sums of (i+1)/2^i. -/
def numerator : Nat → Nat
  | 0 => 0
  | n+1 => 2 * numerator n + (n+1)

theorem geometric (n : Nat) : numerator n + n + 2 = 2 * 2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [numerator, Nat.pow_succ]
    omega

end MathematicalInvention.Multiscale
