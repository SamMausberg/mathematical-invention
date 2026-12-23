import Std

/-!
# Simultaneous scalar readings

An estimate uniform in the signs controls the sum of absolute errors
without a factor depending on the number of outputs.
87.9 Simultaneous readings
https://github.com/SamMausberg/mathematical-invention/blob/main/tex/routing/sections/norm-slack.tex#L395 · robustness:signed · SignedReadings.simultaneous
-/

open Std Lean.Grind Lean.Grind.AddCommGroup Lean.Grind.AddCommMonoid

namespace MathematicalInvention.SignedReadings

variable {R I E : Type} [CommRing R] [LE R] [LT R] [IsLinearOrder R]
    [LawfulOrderLT R] [OrderedRing R] [DecidableLE R] [AddCommGroup E]

def combine (y : I → E) (keep : I → Bool) (l : List I) :=
  (l.map fun i => if keep i then y i else -y i).sum

def magnitude (x : R) := if 0 ≤ x then x else -x

theorem simultaneous (l : List I) (y : I → E) (f : E → R)
    (size : E → R) (e : I → R) (k B : R)
    (add : ∀ x y, f (x+y) = f x + f y)
    (test : ∀ x, k * f x ≤ size x)
    (reading : ∀ i ∈ l, e i = 2 * f (y i))
    (joint : ∀ keep, 2 * size (combine y keep l) ≤ B) :
    k * (l.map fun i => magnitude (e i)).sum ≤ B := by
  have zero : f 0 = 0 := by
    have h := add 0 0
    rw [add_zero] at h
    grind
  have neg (x : E) : f (-x) = -f x := by
    have h := add x (-x)
    rw [add_neg_cancel, zero] at h
    grind
  let keep : I → Bool := fun i => decide (0 ≤ e i)
  have step (i : I) (hi : i ∈ l) :
      magnitude (e i) = 2 * f (if keep i then y i else -y i) := by
    simp only [keep, decide_eq_true_eq, magnitude]
    have := reading i hi
    have := neg (y i)
    split <;> grind
  have total (s : List I) (hs : ∀ i ∈ s, i ∈ l) :
      (s.map fun i => magnitude (e i)).sum = 2 * f (combine y keep s) := by
    induction s with
    | nil => simp [combine, zero]; grind
    | cons i t ih =>
      have h := ih (fun j hj => hs j (by simp [hj]))
      have a := step i (hs i (by simp))
      simp only [combine, List.map_cons, List.sum_cons, add] at h ⊢
      grind
  rw [total l (fun _ h => h)]
  have a := test (combine y keep l)
  have b := joint keep
  grind

end MathematicalInvention.SignedReadings
