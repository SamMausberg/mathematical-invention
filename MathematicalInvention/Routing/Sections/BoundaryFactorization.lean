import Std

/-!
# Boundary preservation and the cost of a section

The scalar action is used only to express homogeneity. Size is
measured on the source of the quotient, including on its kernel.
67.1 Restriction to cycles
https://github.com/SamMausberg/mathematical-invention/blob/main/tex/routing/sections/boundary-factorization.tex#L7 · selection:kernel · Selection.kernel_bound
67.2 Factorization
https://github.com/SamMausberg/mathematical-invention/blob/main/tex/routing/sections/boundary-factorization.tex#L17 · selection:factor · Selection.factor
-/

open Std Lean.Grind Lean.Grind.AddCommMonoid Lean.Grind.AddCommGroup
namespace MathematicalInvention.Selection

variable {F X E : Type} [CommRing F] [LE F] [LT F] [IsLinearOrder F]
    [LawfulOrderLT F] [OrderedRing F] [AddCommGroup E] [AddCommGroup X]
    [SMul F E] [SMul F X]

def Linear (F : Type) {V W : Type} [Add V] [Add W] [SMul F V] [SMul F W]
    (f : V → W) : Prop :=
  (∀ a b, f (a+b) = f a + f b) ∧ ∀ (c : F) a, f (c • a) = c • f a

structure Size (n : E → F) : Prop where
  zero : n 0 = 0
  triangle : ∀ x y, n (x+y) ≤ n x + n y
  even : ∀ x, n (-x) = n x

/-- The section norm uses the quotient norm on X, so its bound is
tested on the image under B of every input. -/
def Least (n : E → F) (B : E → X) (b : F) : Prop :=
  ∀ K : X → E, Linear F K → (∀ x, B (K x) = x) →
    ∀ c : F, (∀ y, n (K (B y)) ≤ c * n y) → b ≤ c

/-- Only the restriction to the kernel enters the error term. -/
theorem kernel_bound {n : E → F} (size : Size n)
    (B : E → X) (J : X → E) (A : E → E)
    (hB : Linear F B) (hJ : Linear F J) (hA : Linear F A)
    (right : ∀ x, B (J x) = x) (preserve : ∀ y, B (A y) = B y)
    {b D u : F} (least : Least n B b)
    (base : ∀ y, n (J (B y)) ≤ b * n y)
    (bound : ∀ y, n (A y) ≤ D * n y)
    (hu : 0 ≤ u) (err : ∀ y, B y = 0 → n (A y) ≤ u * n y) :
    b ≤ D + (1+b)*u := by
  have lin : Linear F (fun x => A (J x)) := by
    constructor
    · intro x y
      dsimp only
      rw [hJ.1, hA.1]
    · intro c x
      dsimp only
      rw [hJ.2, hA.2]
  apply least _ lin (fun x => (preserve _).trans (right x))
  intro y
  let z := J (B y) - y
  have add : y + z = J (B y) := by unfold z; rw [add_comm, sub_add_cancel]
  have hz : B z = 0 := by
    have e := hB.1 y z
    rw [add, right] at e
    have h := congrArg (fun x => -B y + x) e
    rw [← add_assoc, neg_add_cancel, zero_add] at h
    exact h.symm
  have nz : n z ≤ (1+b) * n y := by
    have h := size.triangle (J (B y)) (-y)
    rw [size.even] at h
    have := base y
    unfold z
    rw [sub_eq_add_neg]
    grind
  have m := OrderedRing.mul_nonneg hu (show 0 ≤ (1+b)*n y - n z by grind)
  have h := size.triangle (A y) (A z)
  have h' := hA.1 y z
  rw [add] at h'
  rw [h']
  have := bound y
  have := err z hz
  grind

/-- Agreement with a map factoring through B implies a bound on
the kernel. That map is not required to be a section. -/
theorem factor {n : E → F} (size : Size n)
    (B : E → X) (J : X → E) (A W : E → E)
    (hB : Linear F B) (hJ : Linear F J) (hA : Linear F A)
    (right : ∀ x, B (J x) = x) (preserve : ∀ y, B (A y) = B y)
    (hW : Linear F W) (vanish : ∀ y, B y = 0 → W y = 0)
    {b D u : F} (least : Least n B b) (base : ∀ y, n (J (B y)) ≤ b * n y)
    (bound : ∀ y, n (A y) ≤ D * n y)
    (hu : 0 ≤ u) (diff : ∀ y, n (A y - W y) ≤ u * n y) :
    b ≤ D + (1+b)*u ∧ ((∀ y, B (W y) = B y) → b ≤ D + u) := by
  constructor
  · apply kernel_bound size B J A hB hJ hA right preserve least base bound hu
    intro y e
    have h := diff y
    rw [vanish y e, sub_eq_add_neg, neg_zero, add_zero] at h
    exact h
  · intro hw
    have z (y : E) (e : B y = 0) : n (W y) ≤ 0 * n y := by
      rw [vanish y e, size.zero]
      grind
    have wbound (y : E) : n (W y) ≤ (D+u) * n y := by
      have h := size.triangle (W y - A y) (A y)
      rw [sub_add_cancel] at h
      have swap : W y - A y = -(A y - W y) := by
        rw [sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg, add_comm]
      rw [swap, size.even] at h
      have := bound y
      have := diff y
      grind
    have := kernel_bound size B J W hB hJ hW right hw least base wbound (le_refl _) z
    grind

end MathematicalInvention.Selection
