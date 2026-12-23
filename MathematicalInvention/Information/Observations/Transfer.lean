import Std

/-!
# Transferring a change of section

Two sections on a reference space have the same boundary. Pull their
difference back along a presentation and a reading of the current
space. The estimate needs only their respective size bounds.
92.5 Transfer of a section
https://github.com/SamMausberg/mathematical-invention/blob/main/tex/information/observations/prior-substitution.tex#L168 · substitution:transfer · Transfer.transport
-/

open Std Lean.Grind Lean.Grind.AddCommGroup Lean.Grind.AddCommMonoid

namespace MathematicalInvention.Transfer

variable {R F X W A D S : Type} [CommRing R] [LE R] [LT R] [IsLinearOrder R]
    [LawfulOrderLT R] [OrderedRing R] [AddCommGroup F] [AddCommGroup X]
    [AddCommGroup W] [AddCommGroup A] [AddCommGroup D]

def Additive {U V : Type} [Add U] [Add V] (f : U → V) :=
  ∀ x y, f (x+y) = f x + f y

def change (V : W → F) (H U : A → F) (T : D → A) (M : W → D) (x : W) :=
  V x + (H (T (M x)) - U (T (M x)))

theorem transport (B : F → X) (incl : W → X)
    (V : W → F) (H U : A → F) (T : D → A) (M : W → D) (i : S → W) (j : S → A)
    (p : W → R) (q : A → R) (d : D → R) (f : F → R)
    (b c h u : R)
    (addB : Additive B) (addV : Additive V) (addH : Additive H)
    (addU : Additive U) (addT : Additive T) (addM : Additive M)
    (sec : ∀ w, B (V w) = incl w) (same : ∀ a, B (H a) = B (U a))
    (read : ∀ s, T (M (i s)) = j s) (old : ∀ s, V (i s) = U (j s))
    (plus : ∀ x y, f (x+y) ≤ f x + f y) (symm : ∀ x, f (-x) = f x)
    (hb : 0 ≤ b) (hh : 0 ≤ h) (hu : 0 ≤ u)
    (view : ∀ x, d (M x) ≤ p x) (present : ∀ x, q (T x) ≤ b * d x)
    (price : ∀ x, f (V x) ≤ c * p x)
    (newPrice : ∀ a, f (H a) ≤ h * q a) (prior : ∀ a, f (U a) ≤ u * q a) :
    Additive (change V H U T M) ∧
    (∀ w, B (change V H U T M w) = incl w) ∧
    (∀ s, change V H U T M (i s) = H (j s)) ∧
    (∀ w, f (change V H U T M w) ≤ (c + b * (h+u)) * p w) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y
    unfold change
    rw [addV, addM, addT, addH, addU]
    simp only [sub_eq_add_neg, neg_add, add_assoc, add_left_comm]
  · intro w
    have hz (a : A) : B (H a - U a) = 0 := by
      have t := addB (H a - U a) (U a)
      rw [sub_add_cancel, same] at t
      have z := congrArg (fun x => x - B (U a)) t
      rw [sub_self, add_sub_cancel] at z
      exact z.symm
    rw [change, addB, sec, hz, add_zero]
  · intro s
    rw [change, read, old, add_comm, sub_add_cancel]
  · intro w
    have a := OrderedRing.mul_le_mul_of_nonneg_left (view w) hb
    have e := le_trans (present (M w)) a
    have k := le_trans (newPrice _) (OrderedRing.mul_le_mul_of_nonneg_left e hh)
    have l := le_trans (prior _) (OrderedRing.mul_le_mul_of_nonneg_left e hu)
    have m := plus (H (T (M w))) (-U (T (M w)))
    rw [symm] at m
    have n := plus (V w) (H (T (M w)) + -U (T (M w)))
    have := price w
    rw [change, sub_eq_add_neg]
    grind

end MathematicalInvention.Transfer
