import Std

/-! # 38.2 Negative tests

https://github.com/SamMausberg/mathematical-invention/blob/main/tex/information/decisions/pool-certificates.tex#L33 · pools:negative · PoolTests.avoidance

A binary tree queries whether a pool meets the defective set. Each
leaf reports a label. The conclusion uses only pools answered negatively.
-/

namespace MathematicalInvention.PoolTests

variable {X : Type u}

abbrev Family (X : Type u) := (X → Prop) → Prop

inductive Tree (X : Type u) where
  | report (label : X)
  | test (pool : X → Prop) (positive negative : Tree X)

def Hits (d r : X → Prop) : Prop := ∃ x, d x ∧ r x

def Join (z r : X → Prop) : X → Prop := fun x => z x ∨ r x

open Classical in
noncomputable def answer (d : X → Prop) : Tree X → X
  | .report x => x
  | .test r yes no => if Hits d r then answer d yes else answer d no

open Classical in
noncomputable def negatives (d : X → Prop) : Tree X → X → Prop
  | .report _ => fun _ => False
  | .test r yes no =>
    if Hits d r then negatives d yes else Join r (negatives d no)

def Hereditary (small : Family X) : Prop :=
  ∀ {z w}, (∀ x, z x → w x) → small w → small z

private theorem simulate (small : Family X) (down : Hereditary small) (t : Tree X) :
    ∀ z, small z → ∃ w x, small w ∧ (∀ y, z y → w y) ∧
      ∀ d : X → Prop, ¬ Hits d w → d (answer d t) →
        small (Join z (negatives d t)) → d x := by
  classical
  induction t with
  | report x =>
    intro z hz
    exact ⟨z, x, hz, fun _ h => h, fun _ _ h _ => h⟩
  | test r yes no pos neg =>
    intro z hz
    by_cases h : small (Join z r)
    · obtain ⟨w, x, hw, sub, step⟩ := neg _ h
      refine ⟨w, x, hw, fun y hy => sub y (.inl hy), ?_⟩
      intro d miss ok few
      have hr : ¬ Hits d r := by
        rintro ⟨y, dy, ry⟩
        exact miss ⟨y, dy, sub y (.inr ry)⟩
      simp only [answer, negatives, if_neg hr] at ok few
      apply step d miss ok
      exact down (fun _ hy => or_assoc.mp hy) few
    · obtain ⟨w, x, hw, sub, step⟩ := pos z hz
      refine ⟨w, x, hw, sub, ?_⟩
      intro d miss ok few
      by_cases hr : Hits d r
      · simp only [answer, negatives, if_pos hr] at ok few
        exact step d miss ok few
      · simp only [negatives, if_neg hr] at few
        exact False.elim (h (down (fun _ hy => Or.imp_right Or.inl hy) few))

/-- Outside one small set and one extra label, every correct run
certifies a set outside the hereditary family. -/
theorem avoidance (small : Family X) (down : Hereditary small)
    (empty : small (fun _ => False)) (t : Tree X) :
    ∃ w x, small w ∧ ∀ d : X → Prop, ¬ Hits d w → ¬ d x →
      d (answer d t) → ¬ small (negatives d t) := by
  obtain ⟨w, x, hw, _, step⟩ := simulate small down t _ empty
  refine ⟨w, x, hw, ?_⟩
  intro d miss hx ok few
  exact hx (step d miss ok (down (fun _ hy => hy.elim False.elim id) few))

end MathematicalInvention.PoolTests
