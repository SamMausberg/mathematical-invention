import Std

/-!
# Perturbations of prescribed answers

A linear test on local maps has two bounds. It is small on restrictions
of affordable global maps, and changes little under allowed revisions.
The alternatives below separate one candidate from every such global
map simultaneously. No correctness of the global maps is assumed.
63.1 Two answers
https://github.com/SamMausberg/mathematical-invention/blob/main/tex/routing/extensions/revision-cost.tex#L7 · revision:mixture · Revision.mixture
63.2 Opposite perturbations
https://github.com/SamMausberg/mathematical-invention/blob/main/tex/routing/extensions/revision-cost.tex#L17 · revision:opposite · Revision.opposite
63.3 Vanishing tolerances
https://github.com/SamMausberg/mathematical-invention/blob/main/tex/routing/extensions/revision-cost.tex#L25 · revision:diagonal · Revision.diagonal
-/

open Std Lean.Grind
namespace MathematicalInvention.Revision

variable {F : Type} [CommRing F] [LE F] [LT F] [IsLinearOrder F]
  [LawfulOrderLT F] [OrderedRing F]
variable {L G : Type}

/-- Affordable global maps whose restrictions may be revised. -/
def Possible (cost : G → F) (dist : G → L → F) (C η : F) (x : L) : Prop :=
  ∃ r, cost r ≤ C ∧ dist r x ≤ η

structure Test (cost : G → F) (dist : G → L → F) (C η H ε : F)
    (m : L → F) (g : G → F) : Prop where
  price : ∀ r, cost r ≤ C → -H ≤ g r ∧ g r ≤ H
  error : ∀ r x, dist r x ≤ η → -ε ≤ m x - g r ∧ m x - g r ≤ ε

variable {cost : G → F} {dist : G → L → F} {C η H ε : F}
  {m : L → F} {g : G → F}

theorem Test.interval (test : Test cost dist C η H ε m g)
    {x : L} (hx : Possible cost dist C η x) :
    -(H+ε) ≤ m x ∧ m x ≤ H+ε := by
  obtain ⟨r, hc, hd⟩ := hx
  have := test.price r hc
  have := test.error r x hd
  grind

/-- A segment from an old optimum to a witness. The sign of the test
may be chosen before applying the theorem. -/
theorem mixture (test : Test cost dist C η H ε m g)
    {x v y : L} {t : F} (ht : t ≤ 1)
    (mix : m y = (1-t)*m x + t*m v)
    (gap : (2-t)*(H+ε) < t*m v) :
    ¬ Possible cost dist C η x ∨ ¬ Possible cost dist C η y := by
  apply Classical.byContradiction
  intro h
  have hx := test.interval (x := x) (by grind)
  have hy := test.interval (x := y) (by grind)
  have := OrderedRing.mul_nonneg (show 0 ≤ 1-t by grind)
    (show 0 ≤ m x + (H+ε) by grind)
  grind

/-- The midpoint can be any prescribed answer. -/
theorem opposite (test : Test cost dist C η H ε m g)
    {x y : L} (gap : 2*(H+ε) < m x - m y) :
    ¬ Possible cost dist C η x ∨ ¬ Possible cost dist C η y := by
  apply Classical.byContradiction
  intro h
  have := test.interval (x := x) (by grind)
  have := test.interval (x := y) (by grind)
  grind

/-- At each grid size one witness suffices for every feasible stage
up to a given finite bound. The predicate decreases with the stage. -/
private theorem finiteStages {X : Type} (init : Nonempty X)
    (p : X → Nat → Prop)
    (weak : ∀ x j k, j ≤ k → p x k → p x j) (b : Nat) :
    ∃ x, ∀ j, j ≤ b → (∃ y, p y j) → p x j := by
  induction b with
  | zero =>
    by_cases h : ∃ y, p y 0
    · obtain ⟨y, hy⟩ := h
      exact ⟨y, fun j hj _ => weak y j 0 hj hy⟩
    · obtain ⟨x⟩ := init
      refine ⟨x, fun j hj hp => ?_⟩
      have : j = 0 := by omega
      exact (h (this ▸ hp)).elim
  | succ b ih =>
    by_cases h : ∃ y, p y (b+1)
    · obtain ⟨y, hy⟩ := h
      exact ⟨y, fun j hj _ => weak y j (b+1) hj hy⟩
    · obtain ⟨x, hx⟩ := ih
      refine ⟨x, fun j hj hp => hx j ?_ hp⟩
      have ne : j ≠ b+1 := fun eq => h (eq ▸ hp)
      omega

/-- Choose answers after fixing the allowed revision sequence. The
radius at each fixed stage must be independent of the grid size. -/
theorem diagonal {T : Type} [LE T] [LT T] [Zero T] [IsPreorder T]
    {X : Nat → Type} (init : ∀ n, Nonempty (X n))
    (P : ∀ n, X n → Nat → T → Prop)
    (weak : ∀ n x j k t r, j ≤ k → t ≤ r → P n x k r → P n x j t)
    (stage : ∀ j, ∃ r, 0 < r ∧ ∃ N, ∀ n, N ≤ n → ∃ x, P n x j r)
    (tol : Nat → T)
    (vanish : ∀ r, 0 < r → ∃ N, ∀ n, N ≤ n → tol n ≤ r) :
    ∃ x : ∀ n, X n, ∀ j, ∃ N, ∀ n, N ≤ n → P n (x n) j (tol n) := by
  have point := fun n => finiteStages (init n) (fun x j => P n x j (tol n))
    (fun x j k hj => weak n x j k _ _ hj (le_refl _)) n
  obtain ⟨x, hx⟩ := Classical.axiomOfChoice point
  refine ⟨x, fun j => ?_⟩
  obtain ⟨r, hr, N, hN⟩ := stage j
  obtain ⟨M, hM⟩ := vanish r hr
  refine ⟨N+M+j, fun n hn => hx n j (by omega) ?_⟩
  obtain ⟨y, hy⟩ := hN n (by omega)
  exact ⟨y, weak n y j j _ r (by omega) (hM n (by omega)) hy⟩

end MathematicalInvention.Revision
