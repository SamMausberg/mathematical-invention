import Std

/-!
# Change of the maximizing color

A single excess controls both levels. If the maximizing color at
the parent fails to win strictly at the child, the child scores
have small spread. No measure or convergence assumption is needed.
100.6 Change of color
https://github.com/SamMausberg/mathematical-invention/blob/main/tex/transport/spatial-limits.tex#L483 · neighbors:spread · ExcessColor.spread
-/

open Std Lean.Grind

namespace MathematicalInvention.ExcessColor

variable {R : Type} [CommRing R] [LE R] [LT R] [IsLinearOrder R]
    [LawfulOrderLT R] [OrderedRing R]

def near {I : Type} [DecidableEq I] (f : I → R) (a : I) (p u d : R) :=
  ∀ i, p + (if i = a then u else 0) - d ≤ f i ∧
       f i ≤ p + (if i = a then u else 0) + d

theorem spread {I : Type} [DecidableEq I] (f g : I → R) (a b c : I)
    (p q u v d : R) (fclose : near f a p u d) (gclose : near g a q v d)
    (nonneg : 0 ≤ v) (bound : v ≤ 4*u)
    (wins : ∀ i, f i ≤ f b) (other : c ≠ b) (loses : g b ≤ g c)
    (i j : I) : g i - g j ≤ 10*d := by
  have h : v ≤ 8*d := by
    have fa := fclose a
    have fb := fclose b
    have gb := gclose b
    have gc := gclose c
    have w := wins a
    by_cases e : a = b
    · subst b
      simp only [if_neg other] at gb gc
      grind
    · simp only [if_neg (Ne.symm e)] at fa fb
      grind
  have gi := gclose i
  have gj := gclose j
  grind

end MathematicalInvention.ExcessColor
