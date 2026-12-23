import Std

/-!
# Persistence of a coefficient under multiplication

Coefficients are indexed from zero. The second factor is given by
its coefficients through degree d. A gap below q prevents all terms
other than its constant term from contributing to coefficient q.
85.1 Coefficient persistence
https://github.com/SamMausberg/mathematical-invention/blob/main/tex/quadrature/advance-streams.tex#L26 · quadrature:persistence · PrefixProduct.barrier
-/

open Std Lean.Grind

namespace MathematicalInvention.PrefixProduct

variable {R : Type} [CommRing R]

def coefficient (a b : Nat → R) (q : Nat) : Nat → R
  | 0 => a q * b 0
  | d+1 => coefficient a b q d + (if d+1 ≤ q then a (q-(d+1)) * b (d+1) else 0)

theorem persists (a b : Nat → R) (n q d : Nat) (h : n+d < 2*q)
    (gap : ∀ j, n < q+j → j < q → a j = 0) :
    coefficient a b q d = a q * b 0 := by
  induction d with
  | zero => rfl
  | succ i ih =>
    rw [coefficient, ih (by omega)]
    split
    · rw [gap (q-(i+1)) (by omega) (by omega)]
      grind
    · grind

/-- A later vanishing coefficient forces at least 2q paid sites if
the additional constant coefficient is a unit. -/
theorem barrier (a b : Nat → R) (n q d : Nat)
    (gap : ∀ j, n < q+j → j < q → a j = 0)
    (initial : a q ≠ 0) (unit : ∃ c, b 0 * c = 1)
    (vanish : coefficient a b q d = 0) : 2*q ≤ n+d := by
  by_cases h : 2*q ≤ n+d
  · exact h
  rw [persists a b n q d (by omega) gap] at vanish
  obtain ⟨c, hc⟩ := unit
  have h' := congrArg (fun x => x * c) vanish
  change a q * b 0 * c = 0 * c at h'
  rw [Lean.Grind.Semiring.mul_assoc, hc] at h'
  grind

end MathematicalInvention.PrefixProduct
