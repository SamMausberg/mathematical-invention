import MathematicalInvention.Symmetry.AdjacentTests

/-! # 27.1 Calibrated gaps

https://github.com/SamMausberg/mathematical-invention/blob/main/tex/symmetry/common-position.tex#L3 · position:gap · Calibration.calibrated_gaps
The two counterexamples use the thresholds of AdjacentTests.
-/

namespace MathematicalInvention.Calibration

structure Calibrated (f : Nat → Bool) : Prop where
  endpoints : f 0 ≠ f 512
  low : ∀ i, i ≤ 15 → f i = f 0
  high : ∀ i, 497 ≤ i → i ≤ 512 → f i = f 512
  grid : ∀ i, 16 ≤ i → i ≤ 496 → i % 16 = 0 → f i = f 16

def height (d : Nat) := 16 * ((d + 15) / 16)

def start (agrees : Bool) (d : Nat) :=
  if agrees then 512 - height d else height d - d

theorem locate {f : Nat → Bool} (hf : Calibrated f) {d : Nat}
    (hd : 1 ≤ d) (hu : d ≤ 256) :
    let i := start (f 16 == f 0) d
    i + d ≤ 512 ∧ f i ≠ f (i + d) := by
  have hm : 16 ≤ height d ∧ height d ≤ 256 ∧
      d ≤ height d ∧ height d ≤ d + 15 ∧ height d % 16 = 0 := by
    unfold height
    omega
  dsimp only [start]
  split
  · next h =>
      refine ⟨by omega, ?_⟩
      rw [hf.grid (512 - height d) (by omega) (by omega) (by omega),
        hf.high (512 - height d + d) (by omega) (by omega), eq_of_beq h]
      exact hf.endpoints
  · next h =>
      refine ⟨by omega, ?_⟩
      rw [hf.low _ (by omega), Nat.sub_add_cancel hm.2.2.1,
        hf.grid (height d) hm.1 (by omega) hm.2.2.2.2]
      intro he
      exact h (beq_iff_eq.mpr he.symm)

abbrev threshold := Decisions.threshold

theorem rivals :
    Calibrated (threshold 15) ∧ Calibrated (threshold 496) ∧
    ∀ i d : Nat, d ≤ 256 →
      threshold 15 i = threshold 15 (i + d) ∨
      threshold 496 i = threshold 496 (i + d) := by
  refine ⟨?_, ?_, ?_⟩
  · constructor <;> intros <;> simp [threshold, Decisions.threshold] <;> omega
  · constructor <;> intros <;> simp [threshold, Decisions.threshold] <;> omega
  · intro i d hd
    by_cases h : 15 < i
    · left
      simp [threshold, Decisions.threshold, h]
      <;> omega
    · right
      have h₁ : ¬496 < i := by omega
      have h₂ : ¬496 < i + d := by omega
      simp [threshold, Decisions.threshold, h₁, h₂]

/-- At any allowed gap, a position fixed before calibration fails for some function. -/
theorem no_common_position {d : Nat} (hd : d ≤ 256) (i : Nat) :
    ∃ f, Calibrated f ∧ f i = f (i + d) := by
  obtain ⟨h₁, h₂, h⟩ := rivals
  rcases h i d hd with e | e
  · exact ⟨_, h₁, e⟩
  · exact ⟨_, h₂, e⟩

/-- A comparison chooses a position for each gap. No choice works without it. -/
theorem calibrated_gaps {d : Nat} (hd : 1 ≤ d) (hu : d ≤ 256) :
    (∀ f, Calibrated f →
      let i := start (f 16 == f 0) d
      i + d ≤ 512 ∧ f i ≠ f (i + d)) ∧
    (∀ i, ∃ f, Calibrated f ∧ f i = f (i + d)) :=
  ⟨fun _ hf => locate hf hd hu, no_common_position hu⟩

end MathematicalInvention.Calibration
