import Std

/-!
# Cleared inequalities for the six-dimensional obstruction
216.2 Two heavy three-spaces
https://github.com/SamMausberg/mathematical-invention/blob/main/tex/demand/selection/strict-coefficients.tex#L48 · counts:six · Heavy.five
-/
namespace MathematicalInvention.Heavy

theorem five (g n : Int) (hn : 0 < n) :
    (n-3*g)*(n+28*g) < 4*n*(n-g) := by
  have a := Int.mul_pos hn hn
  have b : 0 ≤ (168*g-29*n)*(168*g-29*n) := by
    rcases Int.le_total 0 (168*g-29*n) with h|h
    · exact Int.mul_nonneg h h
    · have t := Int.mul_nonneg (Int.neg_nonneg.mpr h) (Int.neg_nonneg.mpr h)
      grind
  grind

theorem strictRatio (A q : Int) (ha : 0 < A) (hq : 1 < q) :
    (A-1)*(q*q*A-1) < (q*A-1)*(q*A-1) := by
  have b := Int.mul_pos ha (Int.mul_pos (show 0 < q-1 by omega) (show 0 < q-1 by omega))
  grind

theorem small (g n : Int) (hn : 0 < n) (lo : 3*n ≤ 28*g) (hi : 7*g ≤ n) :
    9*(n-g) ≤ 75*g ∧
    50*(2*(n-g)-3*g)+246*g < 100*n ∧
    23*(n+6*g) < 50*n ∧ 4*(10*g)-3*n ≤ 19*n / 7 ∧
    (8*g < n → 41*(n+28*g) < 200*n) ∧
    (n ≤ 8*g → 21*(n-g) ≤ 150*g ∧ 79*(n+28*g) < 400*n) := by
  omega

end MathematicalInvention.Heavy
