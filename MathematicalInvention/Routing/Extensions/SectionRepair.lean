import Std

/-!
# Correcting and restricting additive sections

All norms below are used through pointwise size bounds. The field
of scalars may be replaced by a linearly ordered commutative ring.
74.2 Correction on a superspace
https://github.com/SamMausberg/mathematical-invention/blob/main/tex/routing/extensions/quotient-histories.tex#L65 · alternatives:repair · SectionRepair.repair
74.3 Restriction of a discrepancy
https://github.com/SamMausberg/mathematical-invention/blob/main/tex/routing/extensions/quotient-histories.tex#L74 · alternatives:enforce · SectionRepair.enforce
-/

open Std Lean.Grind Lean.Grind.AddCommMonoid Lean.Grind.AddCommGroup

namespace MathematicalInvention.SectionRepair

variable {R S W F L : Type} [CommRing R] [LE R] [LT R] [IsLinearOrder R]
    [LawfulOrderLT R] [OrderedRing R] [AddCommGroup W]
    [AddCommGroup F] [AddCommGroup L]

def Additive {A D : Type} [Add A] [Add D] (g : A → D) : Prop :=
  ∀ a b, g (a + b) = g a + g b

def corrected (V : W → F) (P : F → L) (Y : L → F) (x : W) :=
  V x + Y (P (V x))

/-- The boundary may have values in a larger space than W. -/
theorem repair {X : Type} [AddCommGroup X]
    (B : F → X) (incl : W → X) (i : S → W) (j : S → L)
    (V : W → F) (P : F → L) (Y : L → F)
    (nF : F → R) (nL : L → R) (nW : W → R) (c : R)
    (tri : ∀ x y, nF (x+y) ≤ nF x + nF y)
    (hb : Additive B) (hv : Additive V) (hp : Additive P) (hy : Additive Y)
    (sec : ∀ w, B (V w) = incl w) (cycle : ∀ l, B (Y l) = 0)
    (old : ∀ s, P (V (i s)) = j s)
    (unit : ∀ w, nF (V w) ≤ nW w) (contract : ∀ f, nL (P f) ≤ nF f)
    (hc : 0 ≤ c) (size : ∀ l, nF (Y l) ≤ c * nL l) :
    Additive (corrected V P Y) ∧ (∀ w, B (corrected V P Y w) = incl w) ∧
    (∀ s, corrected V P Y (i s) = V (i s) + Y (j s)) ∧
    (∀ w, nF (corrected V P Y w) ≤ (1+c) * nW w) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b
    unfold corrected
    rw [hv, hp, hy]
    simp only [add_comm, add_left_comm]
  · intro w
    unfold corrected
    rw [hb, sec, cycle, add_zero]
  · intro s
    unfold corrected
    rw [old]
  · intro w
    have a := unit w
    have b := contract (V w)
    have d := size (P (V w))
    have e := tri (V w) (Y (P (V w)))
    have f := OrderedRing.mul_nonneg hc (show 0 ≤ nW w - nL (P (V w)) by grind)
    unfold corrected
    grind

def discrepancy (V : W → F) (T : L → W) (J : L → F) (x : L) :=
  V (T x) - J x

/-- This direction only uses that T and J are contractions and
give the same prescribed boundary after lifting by V. -/
theorem enforce {X : Type} [AddCommGroup X]
    (B : F → X) (incl : W → X) (i : S → W) (j : S → L)
    (V : W → F) (T : L → W) (J : L → F)
    (nF : F → R) (nL : L → R) (nW : W → R) (c : R)
    (tri : ∀ x y, nF (x+y) ≤ nF x + nF y)
    (symm : ∀ y, nF (-y) = nF y)
    (hb : Additive B) (hv : Additive V) (ht : Additive T) (hj : Additive J)
    (sec : ∀ w, B (V w) = incl w) (boundary : ∀ l, B (J l) = incl (T l))
    (old : ∀ s, T (j s) = i s)
    (unit : ∀ l, nF (J l) ≤ nL l) (contract : ∀ l, nW (T l) ≤ nL l)
    (hc : 0 ≤ c) (size : ∀ w, nF (V w) ≤ c * nW w) :
    Additive (discrepancy V T J) ∧ (∀ l, B (discrepancy V T J l) = 0) ∧
    (∀ s, discrepancy V T J (j s) = V (i s) - J (j s)) ∧
    (∀ l, nF (discrepancy V T J l) ≤ (1+c) * nL l) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b
    unfold discrepancy
    rw [ht, hv, hj]
    simp only [sub_eq_add_neg, neg_add, add_assoc, add_left_comm]
  · intro l
    have h := hb (V (T l) - J l) (J l)
    rw [sub_add_cancel, sec, boundary] at h
    have h' := congrArg (fun y => y - incl (T l)) h
    rw [sub_self, add_sub_cancel] at h'
    exact h'.symm
  · intro s
    unfold discrepancy
    rw [old]
  · intro l
    have h := tri (V (T l)) (-J l)
    rw [symm] at h
    have a := size (T l)
    have b := unit l
    have d := contract l
    have e := OrderedRing.mul_nonneg hc (show 0 ≤ nL l - nW (T l) by grind)
    unfold discrepancy
    rw [sub_eq_add_neg]
    grind

end MathematicalInvention.SectionRepair
