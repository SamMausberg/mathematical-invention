import MathematicalInvention.Information.Observations.GridLottery

/-!
# Mixtures with mass at the last grid

Append a terminal jump with the same reciprocal weight. Its contribution
to the integral is zero, and the extended cost doubles at the endpoints.
96.1 Regional costs
https://github.com/SamMausberg/mathematical-invention/blob/main/tex/quadrature/regional-costs.tex#L31 · regional:envelopes · RegionalCosts.mixture
-/

open Std Lean.Grind MathematicalInvention.GridLottery

namespace MathematicalInvention.RegionalCosts

variable {R : Type} [CommRing R] [LE R] [LT R] [IsLinearOrder R]
    [LawfulOrderLT R] [OrderedRing R]

theorem mixture (f w : Nat → R) (n : Nat) (hw : w 0 = 2 * w n)
    (up : ∀ i, i < n → f i ≤ f (i+1)) (last : f n ≤ 2 * f 0) :
    ∃ v, (∀ i, i ≤ n → 0 ≤ v i) ∧
      (∀ i, i < n → v i = f (i+1) - f i) ∧ v n = 2 * f 0 - f n ∧
      (∀ i, i ≤ n → cost (n+1) v i = f i) ∧
      mass w v (n+1) = integral w f n := by
  let x := fun i => if i ≤ n then f i else 2 * f 0
  let u := fun i => if i ≤ n then w i else w n
  have out : ¬ n+1 ≤ n := by omega
  have hx : x (n+1) = 2 * x 0 := by simp [x, out]
  have hu : u 0 = 2 * u (n+1) := by simpa [u, out] using hw
  obtain ⟨cf, mf⟩ := profile u x (n+1) hu hx
  have step (i : Nat) (hi : i < n) : jump x i = f (i+1) - f i := by
    simp [jump, x, show i ≤ n by omega, show i+1 ≤ n by omega]
  have endpt : jump x n = 2 * f 0 - f n := by simp [jump, x, out]
  refine ⟨jump x, ?_, step, endpt, ?_, ?_⟩
  · intro i hi
    by_cases h : i = n
    · rw [h, endpt]; grind
    · have h' : i < n := by omega
      rw [step _ h']
      have := up i h'
      grind
  · intro i hi
    rw [cf]
    simp [x, hi]
  · have same {a b : Nat → R} (k : Nat) (eq : ∀ i, i < k → a i = b i) :
        total a k = total b k := by
      induction k with
      | zero => rfl
      | succ i ih =>
        rw [total, total, eq i (by omega), ih (fun j hj => eq j (by omega))]
    have weights : mass w (jump x) (n+1) = mass u (jump x) (n+1) := by
      apply same
      intro i hi
      simp [u, show i ≤ n by omega]
    have values : integral u x n = integral w f n := by
      apply same
      intro i hi
      simp [u, x, show i ≤ n by omega, show i+1 ≤ n by omega]
    rw [weights, mf, ← values]
    unfold integral
    rw [total]
    simp [u]
    grind

end MathematicalInvention.RegionalCosts
