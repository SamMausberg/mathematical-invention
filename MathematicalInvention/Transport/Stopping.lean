import Std

/-!
# Surviving mass in a binary subdivision

A cell fails when its increment lies below the threshold times its
length. Only maximal failed cells are charged. No control on increments
of cells that pass the test is required.
94.1 Surviving mass
https://github.com/SamMausberg/mathematical-invention/blob/main/tex/transport/planar-limits.tex#L38 · planar:stopping · Stopping.survival
-/

open Std Lean.Grind

namespace MathematicalInvention.Stopping

variable {R I : Type} [CommRing R] [LE R] [LT R] [IsLinearOrder R]
    [LawfulOrderLT R] [OrderedRing R] [DecidableLT R]

def retained (l r : I → I) (len t y : I → R) (θ : R) : Nat → I → R
  | 0, i => if y i < θ * len i then 0 else t i
  | n+1, i => if y i < θ * len i then 0 else
      retained l r len t y θ n (l i) + retained l r len t y θ n (r i)

def splits (l r : I → I) (f : I → R) : Prop :=
  ∀ i, f i = f (l i) + f (r i)

/-- The retained mass through any finite depth satisfies the same
estimate. Length and error need only dominate the sums on children. -/
theorem survival (l r : I → I) (len t y err : I → R) (m θ : R)
    (hm : 1 ≤ m) (hθ : 0 ≤ θ)
    (hl : ∀ i, 0 ≤ len i) (he : ∀ i, 0 ≤ err i)
    (sl : ∀ i, len (l i) + len (r i) ≤ len i) (st : splits l r t)
    (se : ∀ i, err (l i) + err (r i) ≤ err i)
    (low : ∀ i, y i < θ * len i → m * t i ≤ len i + (m-1) * y i + err i)
    (n : Nat) (i : I) :
    m * (t i - retained l r len t y θ n i) ≤ (1 + (m-1)*θ) * len i + err i := by
  have h : 0 ≤ m-1 := by grind
  have a := OrderedRing.mul_nonneg h hθ
  have b : 0 ≤ 1 + (m-1)*θ := by grind
  have fail (j : I) (bad : y j < θ * len j) :
      m * t j ≤ (1 + (m-1)*θ) * len j + err j := by
    have := low j bad
    have := OrderedRing.mul_le_mul_of_nonneg_left (le_of_lt bad) h
    grind
  induction n generalizing i with
  | zero =>
    rw [retained]
    split
    · rename_i bad
      have := fail i bad
      grind
    · have := OrderedRing.mul_nonneg b (hl i)
      have := he i
      grind
  | succ n ih =>
    rw [retained]
    split
    · rename_i bad
      have := fail i bad
      grind
    · have tl := ih (l i)
      have tr := ih (r i)
      have := OrderedRing.mul_le_mul_of_nonneg_left (sl i) b
      have := se i
      rw [st i]
      grind

end MathematicalInvention.Stopping
