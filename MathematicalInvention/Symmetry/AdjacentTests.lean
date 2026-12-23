import Std

/-! # 18.3 Adjacent tests

https://github.com/SamMausberg/mathematical-invention/blob/main/tex/symmetry/anonymous-questions.tex#L68 · decision:probes · Decisions.probes_iff
-/

namespace MathematicalInvention.Decisions

/-- A decision with its only change between k and k + 1. -/
def threshold (k n : Nat) : Bool := decide (k < n)

theorem threshold_change (k i : Nat) :
    threshold k i ≠ threshold k (i + 1) ↔ i = k := by
  unfold threshold
  by_cases h : i ≤ k
  · rw [decide_eq_false (show ¬ k < i by omega)]
    by_cases h' : k < i + 1
    · rw [decide_eq_true h']
      simp [show i = k by omega]
    · rw [decide_eq_false h']
      simp [show i ≠ k by omega]
  · rw [decide_eq_true (show k < i by omega), decide_eq_true (show k < i + 1 by omega)]
    simp [show i ≠ k by omega]

/-- Different endpoint decisions force an adjacent change in the interval. -/
theorem adjacent {a b : Nat} (hab : a ≤ b) (f : Nat → Bool) (hne : f a ≠ f b) :
    ∃ i, a ≤ i ∧ i < b ∧ f i ≠ f (i + 1) := by
  induction b with
  | zero =>
    exact False.elim (hne (congrArg f (show a = 0 by omega)))
  | succ b ih =>
    have h : a ≤ b := by
      by_cases h' : a = b + 1
      · exact False.elim (hne (congrArg f h'))
      · omega
    by_cases he : f a = f b
    · exact ⟨b, h, Nat.lt_succ_self b, fun e => hne (he.trans e)⟩
    · obtain ⟨i,ha,hb,hi⟩ := ih h he
      exact ⟨i, ha, Nat.lt_succ_of_lt hb, hi⟩

/-- A fixed family of probes detects every endpoint contrast precisely
when it contains every adjacent step in the interval. -/
theorem probes_iff {a b : Nat} (hab : a ≤ b) (S : Nat → Prop) :
    (∀ f : Nat → Bool, f a ≠ f b → ∃ i, S i ∧ f i ≠ f (i + 1)) ↔
    ∀ i, a ≤ i → i < b → S i := by
  constructor
  · intro all k ha hb
    have change : threshold k a ≠ threshold k b := by
      unfold threshold
      rw [decide_eq_false (show ¬ k < a by omega), decide_eq_true hb]
      decide
    obtain ⟨i, hi, hx⟩ := all (threshold k) change
    rwa [← (threshold_change k i).mp hx]
  · intro cover f hne
    obtain ⟨i, ha, hb, hi⟩ := adjacent hab f hne
    exact ⟨i, cover i ha hb, hi⟩

end MathematicalInvention.Decisions
