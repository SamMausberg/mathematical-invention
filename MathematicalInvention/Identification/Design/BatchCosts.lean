import Std

/-!
# Combined cost of two candidates on one transcript

Weights include the common discount for list misses. A candidate
outside a list pays the full weight. After both have entered,
separation costs at least half the weight between them. All costs
can be scaled to integers.
125.2 Geometric batches
https://github.com/SamMausberg/mathematical-invention/blob/main/tex/identification/design/feedback-queries.tex#L56 · law:batches · BatchCosts.separation
-/

namespace MathematicalInvention.BatchCosts

/-- Final weight, current weight, sum of remaining preliminary weights,
entry flags, and remaining errors of the two candidates. -/
inductive Run (last : Nat) : Nat → Nat → Bool → Bool → Nat → Nat → Prop where
  | finish {w a b x y} (sep : a = true → b = true → last ≤ 2 * (x + y)) :
      Run last w 0 a b x y
  | step {w s a b x y l r i j}
      (missA : i = false → w ≤ l) (missB : j = false → w ≤ r)
      (sep : a = true → b = true → w ≤ 2 * (l + r))
      (tail : Run last (2*w) s (a || i) (b || j) x y) :
      Run last w (w+s) a b (l+x) (r+y)

theorem dichotomy {f w s : Nat} {a b : Bool} {x y : Nat}
    (h : Run f w s a b x y) :
    (a = false ∧ s ≤ x) ∨ (b = false ∧ s ≤ y) ∨
    (if a && b then s + f ≤ 2 * (x+y) else s + f ≤ 2 * (x+y) + w) := by
  induction h with
  | @finish w a b x y sep =>
    cases a <;> cases b <;> simp_all
  | @step w s a b x y l r i j missA missB sep _ ih =>
    rcases ih with ⟨out, low⟩ | ⟨out, low⟩ | price
    · simp only [Bool.or_eq_false_iff] at out
      exact .inl ⟨out.1, Nat.add_le_add (missA out.2) low⟩
    · simp only [Bool.or_eq_false_iff] at out
      exact .inr (.inl ⟨out.1, Nat.add_le_add (missB out.2) low⟩)
    right
    split at price
    · split
      · obtain ⟨ha, hb⟩ := Bool.and_eq_true _ _ |>.mp (by assumption)
        have := sep ha hb
        omega
      · omega
    · rename_i missing
      have absent : (a = false ∧ i = false) ∨ (b = false ∧ j = false) := by
        by_cases ha : a = false ∧ i = false
        · exact Or.inl ha
        · right
          simp at missing
          exact missing (by cases a <;> cases i <;> simp_all)
      rcases absent with ⟨ha, hi⟩ | ⟨hb, hj⟩
      · have := missA hi
        simp [ha]
        omega
      · have := missB hj
        simp [hb]
        omega

theorem separation {w s x y budget : Nat}
    (h : Run (3*s+w) w s false false x y) (small : budget < s)
    (first : x ≤ budget) (second : y ≤ budget) : False := by
  have cost := dichotomy h
  simp only [Bool.false_and, Bool.false_eq_true, if_false] at cost
  omega

end MathematicalInvention.BatchCosts
