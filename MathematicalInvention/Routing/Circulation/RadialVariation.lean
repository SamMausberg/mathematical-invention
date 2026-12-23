import Std

/-!
# Signed radial variation on a cubic wedge

For the column in t, d increases the sum of the two off-diagonal
multipliers and g changes the diagonal multiplier. The choice of the
coefficient functions and the integration by parts are separate.
54.1 Radial derivatives
https://github.com/SamMausberg/mathematical-invention/blob/main/tex/routing/circulation/cubic-radial-bounds.tex#L27 · cubic:calibration · RadialVariation.calibration
54.2 Equality in a column
https://github.com/SamMausberg/mathematical-invention/blob/main/tex/routing/circulation/cubic-radial-bounds.tex#L42 · cubic:equality · RadialVariation.equality
-/

open Std Lean.Grind

namespace MathematicalInvention.RadialVariation
variable {R : Type} [CommRing R] [LE R] [LT R] [IsLinearOrder R]
  [LawfulOrderLT R] [OrderedRing R] [DecidableLE R]

def mag (x : R) := if 0 ≤ x then x else -x

private theorem lower (x : R) : x ≤ mag x ∧ -x ≤ mag x := by
  unfold mag
  split <;> grind

def column (t u f x : R) := mag x + mag (u*x) + mag (f+t*x)

def test (t u f x d g : R) := (-1-u+d)*x + (1+g)*(f+t*x)

structure Range (u d g : R) : Prop where
  off : 0 ≤ d
  upper : d ≤ 2*(1+u)
  diag : -2 ≤ g
  lower : g ≤ 0

private theorem parts {u d g : R} (h : Range u d g) (x y : R) :
    (-1-u+d)*x ≤ mag x + mag (u*x) ∧ (1+g)*y ≤ mag y := by
  have := lower x
  have := lower (u*x)
  have := lower y
  constructor
  · by_cases hx : 0 ≤ x
    · have := OrderedRing.mul_nonneg (show 0 ≤ 2*(1+u)-d by have := h.upper; grind) hx
      grind
    · have := OrderedRing.mul_nonneg h.off (show 0 ≤ -x by grind)
      grind
  · by_cases hy : 0 ≤ y
    · have := OrderedRing.mul_nonneg (show 0 ≤ -g by have := h.lower; grind) hy
      grind
    · have := OrderedRing.mul_nonneg (show 0 ≤ 2+g by have := h.diag; grind)
        (show 0 ≤ -y by grind)
      grind

theorem column_bound {u d g : R} (h : Range u d g) (t f x : R) :
    test t u f x d g ≤ column t u f x := by
  have := parts h x (f+t*x)
  unfold test column
  grind

/-- On singular derivative mass f = 0. At interior coefficients equality
forces x = 0 there, even along a change of sign of the adjustment. -/
theorem equality {t u f x d g : R} (h : Range u d g)
    (ht : 0 < t) (hd : d < 2*(1+u)) (hg : -2 < g)
    (eq : test t u f x d g = column t u f x) :
    (0 < d → x = 0) ∧ (g < 0 → f+t*x = 0) ∧ (f = 0 → x = 0) := by
  have := parts h x (f+t*x)
  have := lower x
  have := lower (u*x)
  have := lower (f+t*x)
  unfold test column at eq
  have nx : x ≤ 0 := by
    apply Classical.byContradiction
    intro hpos
    have := OrderedRing.mul_pos (show 0 < 2*(1+u)-d by grind) (show 0 < x by grind)
    grind
  have ny : 0 ≤ f+t*x := by
    apply Classical.byContradiction
    intro hneg
    have := OrderedRing.mul_pos (show 0 < 2+g by grind) (show 0 < -(f+t*x) by grind)
    grind
  refine ⟨?_,?_,?_⟩
  · intro hpos
    apply Classical.byContradiction
    intro hn
    have := OrderedRing.mul_pos hpos (show 0 < -x by grind)
    grind
  · intro hneg
    apply Classical.byContradiction
    intro hn
    have := OrderedRing.mul_pos (show 0 < -g by grind) (show 0 < f+t*x by grind)
    grind
  · intro hf
    apply Classical.byContradiction
    intro hn
    have := OrderedRing.mul_pos ht (show 0 < -x by grind)
    grind

def variation (t u f x y : R) :=
  mag (-(2*f+t*x+u*y)) + mag (-t*(3*f+t*x+u*y)) +
  mag (-u*(3*f+t*x+u*y)) + column t u f x + column u t f y

def coeff (t u : R) := t*t+2*t+t*u-1-u

/-- The nine entries of the derivative matrix, with signed f.
The first and second pairs of adjustments correspond to t and u. -/
theorem calibration {u d g t e h : R} (hx : Range u d g) (hy : Range t e h)
    (f x y : R) :
    (4+3*t+3*u+g+h)*f + (coeff t u + d+t*g)*x + (coeff u t + e+u*h)*y ≤
      variation t u f x y := by
  have a := column_bound hx t f x
  have b := column_bound hy u f y
  have c := lower (-(2*f+t*x+u*y))
  have z := lower (-t*(3*f+t*x+u*y))
  have w := lower (-u*(3*f+t*x+u*y))
  unfold test at a b
  unfold coeff variation
  grind

end MathematicalInvention.RadialVariation
