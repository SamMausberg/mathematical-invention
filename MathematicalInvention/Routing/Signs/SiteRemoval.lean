import Std

/-!
# Halving finite supports

A is mean transport cost and H is the mean pairing with fixed tests.
Each move controls the changes of both quantities by its work.
82.6 Halving the support
https://github.com/SamMausberg/mathematical-invention/blob/main/tex/routing/signs/transport-cubes.tex#L257 · metriccubes:halving · SiteRemoval.halving
-/

open Std Lean.Grind

namespace MathematicalInvention.SiteRemoval

variable {R X : Type} [CommRing R] [LE R] [LT R] [IsLinearOrder R]
    [LawfulOrderLT R] [OrderedRing R]

private theorem power (B : R) (pos : 0 ≤ B) (j : Nat) :
    1 ≤ (1+2*B)^j := by
  induction j with
  | zero => rw [Semiring.pow_zero]; exact le_refl _
  | succ j ih =>
    rw [Semiring.pow_succ]
    have h : 0 ≤ (1+2*B)^j := le_trans OrderedRing.zero_le_one ih
    have := OrderedRing.mul_nonneg h pos
    grind

/-- No map from arbitrary demands to a canonical smaller support is
needed. Each step can choose the next object independently. -/
theorem halving (sites : X → Nat) (A H : X → R) (B : R) (pos : 0 ≤ B)
    (terminal : ∀ x, sites x ≤ 1 → A x = 0 ∧ H x = 0)
    (step : ∀ x, 1 < sites x → ∃ y w, 2 * sites y ≤ sites x ∧
      A x ≤ A y + w ∧ A y ≤ A x + w ∧ H x ≤ H y + w ∧
      w ≤ B * (A x - H x))
    (j : Nat) (x : X) (size : sites x < 2^(j+1)) :
    2*A x ≤ ((1+2*B)^j-1)*(A x-H x) := by
  induction j generalizing x with
  | zero =>
    have h := terminal x (by omega)
    rw [Semiring.pow_zero, h.1]
    grind
  | succ j ih =>
    by_cases small : sites x ≤ 1
    · have h := terminal x small
      rw [h.1, h.2]
      grind
    obtain ⟨y,w,s,u,v,t,c⟩ := step x (by omega)
    have m : sites y < 2^(j+1) := by
      rw [Nat.pow_succ] at size
      omega
    have old := ih y m
    have exp := power B pos j
    have change : A y - H y ≤ (1+2*B)*(A x-H x) := by grind
    have growth := OrderedRing.mul_nonneg
      (show 0 ≤ (1+2*B)^j-1 by grind)
      (show 0 ≤ (1+2*B)*(A x-H x) - (A y-H y) by grind)
    rw [Semiring.pow_succ]
    grind

end MathematicalInvention.SiteRemoval
