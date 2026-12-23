import Std

/-!
# Preserving prescribed answers

A projection onto the old inputs extends an additive lift. For linear
maps the same formula is linear. The estimate for mean column cost
uses the squared projection masses as data.
64.1 Correction of a section
https://github.com/SamMausberg/mathematical-invention/blob/main/tex/routing/extensions/prescribed-answers.tex#L3 · preservation:correction · PrescribedAnswers.correction
64.2 Mean correction
https://github.com/SamMausberg/mathematical-invention/blob/main/tex/routing/extensions/prescribed-answers.tex#L16 · preservation:mean · PrescribedAnswers.mean_bound
-/

open Std Lean.Grind Lean.Grind.AddCommMonoid Lean.Grind.AddCommGroup
namespace MathematicalInvention.PrescribedAnswers

section
variable {X Y S : Type} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup S]

def Additive {A B : Type} [Add A] [Add B] (f : A → B) : Prop :=
  ∀ a b, f (a + b) = f a + f b

def repair (i : S → X) (P : X → S) (R : X → Y) (U : S → Y) (x : X) :=
  R x + U (P x) - R (i (P x))

/-- A lift through B agreeing exactly on the image of i. -/
theorem correction (B : Y → X) (i : S → X) (P : X → S) (R : X → Y) (U : S → Y)
    (hb : Additive B) (hi : Additive i) (hp : Additive P)
    (hr : Additive R) (hu : Additive U) (proj : ∀ s, P (i s) = s)
    (old : ∀ s, B (U s) = i s) (full : ∀ x, B (R x) = x) :
    Additive (repair i P R U) ∧
    (∀ x, B (repair i P R U x) = x) ∧ (∀ s, repair i P R U (i s) = U s) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    unfold repair
    rw [hr, hp, hu, hi, hr]
    simp only [sub_eq_add_neg, neg_add, add_assoc, add_comm, add_left_comm]
  · intro x
    have sub (a b : Y) : B (a-b) = B a - B b := by
      have h := hb (a-b) b
      rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero] at h
      rw [sub_eq_add_neg a b, h, add_sub_cancel]
    unfold repair
    rw [sub, hb, full, old, full]
    exact add_sub_cancel
  · intro s
    unfold repair
    rw [proj]
    rw [add_comm (R (i s)), add_sub_cancel]
end

variable {F : Type} [CommRing F] [LE F] [LT F] [IsLinearOrder F]
  [LawfulOrderLT F] [OrderedRing F]

private theorem square (x : F) : 0 ≤ x*x := by
  by_cases h : 0 ≤ x
  · exact OrderedRing.mul_nonneg h h
  · have n : 0 ≤ -x := by grind
    have := OrderedRing.mul_nonneg n n
    grind

variable {E : Type}

def count (F : Type) [One F] [Zero F] [Add F] (l : List E) :=
  (l.map fun _ => (1 : F)).sum

private theorem spread (f : E → F) (l : List E) (x : F) :
    2*x*(l.map f).sum ≤ (l.map (fun i => f i*f i)).sum + count F l*x*x := by
  induction l with
  | nil => simp [count]; grind
  | cons i l ih =>
    simp only [count, List.map_cons, List.sum_cons] at *
    have := square (x-f i)
    grind

theorem cauchy (f : E → F) (l : List E) :
    (l.map f).sum * (l.map f).sum ≤ count F l * (l.map (fun i => f i*f i)).sum := by
  induction l with
  | nil => simp [count]
  | cons i l ih =>
    have := spread f l (f i)
    simp only [count, List.map_cons, List.sum_cons] at *
    grind


/-- Squared column lengths of a symmetric idempotent matrix. -/
def mass (l : List E) (P : E → E → F) (i : E) :=
  (l.map (fun j => P j i * P j i)).sum

omit [LE F] [LT F] [IsLinearOrder F] [LawfulOrderLT F] [OrderedRing F] in
theorem projection_trace (l : List E) (P : E → E → F)
    (sym : ∀ i j, P i j = P j i)
    (idem : ∀ i j, (l.map (fun k => P i k * P k j)).sum = P i j) :
    (l.map (mass l P)).sum = (l.map (fun i => P i i)).sum := by
  have dia (i : E) : mass l P i = P i i := by
    have eq : (fun j => P j i * P j i) = (fun j => P i j * P j i) := by
      funext j
      rw [sym i j]
    unfold mass
    rw [eq, idem]
  rw [show mass l P = (fun i => P i i) from funext dia]

/-- With D edges, squared projected masses summing to k and costs
squared bounded by D*A² times these masses, mean cost squared ≤ k*A². -/
theorem mean_bound (l : List E) (P : E → E → F) (cost : E → F) (A : F)
    (sym : ∀ i j, P i j = P j i)
    (idem : ∀ i j, (l.map (fun k => P i k * P k j)).sum = P i j)
    (col : ∀ i ∈ l, cost i * cost i ≤ count F l * (A*A) * mass l P i) :
    (l.map cost).sum * (l.map cost).sum ≤ count F l * count F l * (A*A) * (l.map fun i => P i i).sum := by
  have trace := projection_trace l P sym idem
  let mass := mass l P
  let k := (l.map fun i => P i i).sum
  have bound (a : F) (s : List E) (h : ∀ i ∈ s, cost i * cost i ≤ a * mass i) :
      (s.map fun i => cost i*cost i).sum ≤ a * (s.map mass).sum := by
    induction s with
    | nil => simp; grind
    | cons i s ih =>
      have := h i (by simp)
      have := ih (fun j hj => h j (by simp [hj]))
      simp only [List.map_cons, List.sum_cons]
      grind
  have nonneg (s : List E) : 0 ≤ count F s := by
    induction s with
    | nil => simp [count]
    | cons i s ih =>
      simp only [count, List.map_cons, List.sum_cons] at *
      grind
  have h := bound _ l col
  rw [trace] at h
  have := OrderedRing.mul_nonneg (nonneg l)
    (show 0 ≤ count F l * (A*A) * k - (l.map fun i => cost i*cost i).sum by grind)
  have := cauchy cost l
  grind

end MathematicalInvention.PrescribedAnswers
