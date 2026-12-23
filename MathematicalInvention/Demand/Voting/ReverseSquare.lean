import Std

/-!
# Intermediate answers on a square read from either corner
234.2 Reversing the square
https://github.com/SamMausberg/mathematical-invention/blob/main/tex/demand/voting/neighboring-tables.tex#L58 · neighbor:square · ReverseSquare.split
-/
namespace MathematicalInvention.ReverseSquare

def change (a b : Bool) := a != b

theorem reverse (a b c d : Bool) :
    change (change a b) (change a c) = change (change d b) (change d c) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

def pairs (n z : Int) := z * (n-z)

theorem strict (n z w : Int) (lo : w < z) (hi : z < n-w) : pairs n w < pairs n z := by
  have h := Int.mul_pos (show 0 < z-w by omega) (show 0 < n-z-w by omega)
  unfold pairs
  grind

theorem closed (n z w : Int) (lo : w ≤ z) (hi : z ≤ n-w) : pairs n w ≤ pairs n z := by
  have h := Int.mul_nonneg (show 0 ≤ z-w by omega) (show 0 ≤ n-z-w by omega)
  unfold pairs
  grind

/-- Empirical rates in units of 1/n. The two corner samples need not
be coupled pointwise. The comparison allows a total error budget. -/
theorem gap (n a b d : Int) (l r : List Int)
    (len : l.length = r.length)
    (fwd : ∀ z ∈ l, a ≤ z ∧ z ≤ n-b)
    (rev : ∀ w ∈ r, 0 ≤ w ∧ w ≤ d)
    (small : 2*d ≤ n)
    (err : Int)
    (budget : (l.map (pairs n)).sum ≤ (r.map (pairs n)).sum + err) :
    (l.length : Int) * (pairs n (min a b) - pairs n d) ≤ err := by
  have h : (l.length : Int) * (pairs n (min a b) - pairs n d) ≤
        (l.map (pairs n)).sum - (r.map (pairs n)).sum := by
    clear budget
    induction l generalizing r with
    | nil => cases r <;> simp_all
    | cons z l ih =>
      cases r with
      | nil => simp at len
      | cons w r =>
        have hz := fwd z (by simp)
        have hw := rev w (by simp)
        have hl := closed n z (min a b) (by omega) (by omega)
        have hr := closed n d w (by omega) (by omega)
        have ht := ih r (by simpa using len) (fun x hx => fwd x (by simp [hx]))
          (fun x hx => rev x (by simp [hx]))
        simp only [List.length_cons, Int.natCast_add, Int.natCast_one, Int.add_mul,
          Int.one_mul, List.map_cons, List.sum_cons]
        omega
  omega

theorem split (n a b d : Int) (l r : List Int)
    (len : l.length = r.length) (pos : 0 < l.length)
    (fwd : ∀ z ∈ l, a ≤ z ∧ z ≤ n-b)
    (rev : ∀ w ∈ r, 0 ≤ w ∧ w ≤ d)
    (same : (l.map (pairs n)).sum = (r.map (pairs n)).sum) : min a b ≤ d := by
  by_cases h : min a b ≤ d
  · exact h
  obtain ⟨z,hz⟩ := List.exists_mem_of_length_pos pos
  have h0 := fwd z hz
  have ht := gap n a b d l r len fwd rev (by omega) 0 (by omega)
  have hs := strict n (min a b) d (by omega) (by omega)
  have hp := Int.mul_pos (show 0 < (l.length : Int) by omega)
    (show 0 < pairs n (min a b) - pairs n d by omega)
  omega

theorem quarter (n x d : Int) (cap : 3*x ≤ n) (largest : n-3*x ≤ d)
    (isolated : min x (n-d-x) ≤ d) : 9*n ≤ 4*(2*n+d) := by omega

end MathematicalInvention.ReverseSquare
