import Std

/-!
# Weighted sums under pair constraints

The index list has no repetitions. At most one value can exceed
the common midpoint bound, and all other values pay its excess.
73.3 Weighted pairs
https://github.com/SamMausberg/mathematical-invention/blob/main/tex/routing/signs/local-lifting.tex#L82 · signs:pair · PairBounds.pair
-/

open Std Lean.Grind
namespace MathematicalInvention.PairBounds

variable {F I : Type} [CommRing F] [LE F] [LT F] [IsLinearOrder F]
  [LawfulOrderLT F] [OrderedRing F]

private theorem weighted (l : List I) (t b : I → F) (u : F)
    (pos : ∀ i ∈ l, 0 ≤ t i) (upper : ∀ i ∈ l, b i ≤ u) :
    (l.map fun i => t i * b i).sum ≤ u * (l.map t).sum := by
  induction l with
  | nil => simp; grind
  | cons i l ih =>
    have h := ih (fun j hj => pos j (by simp [hj])) (fun j hj => upper j (by simp [hj]))
    have v := upper i (by simp)
    have := OrderedRing.mul_nonneg (pos i (by simp)) (show 0 ≤ u-b i by grind)
    simp only [List.map_cons, List.sum_cons]
    grind

private theorem exceptional (l : List I) (t b : I → F) (u : F) (j : I)
    (nd : l.Nodup) (hj : j ∈ l) (pos : ∀ i ∈ l, 0 ≤ t i)
    (upper : ∀ i ∈ l, i ≠ j → b i ≤ u) :
    (l.map fun i => t i * b i).sum ≤ u * (l.map t).sum + t j * (b j - u) := by
  induction l with
  | nil => simp at hj
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp nd
    have pos' : ∀ a ∈ l, 0 ≤ t a := fun a ha => pos a (by simp [ha])
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hj with eq|mem
    · subst i
      have h := weighted l t b u pos' (fun a ha => upper a (by simp [ha])
        (fun e => hi (e ▸ ha)))
      grind
    · have h := ih hl mem pos' (fun a ha => upper a (by simp [ha]))
      have v := upper i (by simp) (fun e => hi (e ▸ mem))
      have := OrderedRing.mul_nonneg (pos i (by simp)) (show 0 ≤ u-b i by grind)
      grind

/-- Take r = max (2*M - total weight) 0. -/
theorem pair (l : List I) (t b : I → F) (a c M r : F)
    (nd : l.Nodup) (hc : 0 ≤ c) (pos : ∀ i ∈ l, 0 ≤ t i)
    (mass : ∀ i ∈ l, t i ≤ M) (cap : ∀ i ∈ l, b i ≤ a)
    (two : ∀ i ∈ l, ∀ j ∈ l, i ≠ j → b i + b j ≤ 2*(a-c))
    (hr : 0 ≤ r) (lower : 2*M - (l.map t).sum ≤ r) :
    (l.map fun i => t i * b i).sum ≤ (a-c)*(l.map t).sum + c*r := by
  by_cases major : ∃ j ∈ l, a-c < b j
  · obtain ⟨j,hj,high⟩ := major
    let e := b j - (a-c)
    have range : 0 ≤ e ∧ e ≤ c := by
      have := cap j hj
      unfold e
      grind
    have h := exceptional l t b (a-c-e) j nd hj pos (by
      intro i hi ne
      have := two i hi j hj ne
      unfold e
      grind)
    have mj := mass j hj
    have h₁ := OrderedRing.mul_nonneg range.1
      (show 0 ≤ r - (2*t j - (l.map t).sum) by grind)
    have h₂ := OrderedRing.mul_nonneg (show 0 ≤ c-e by grind) hr
    have eq : b j = a-c+e := by unfold e; grind
    rw [eq] at h
    grind
  · have h := weighted l t b (a-c) pos (fun i hi => by
      have bound : ¬ a-c < b i := fun e => major ⟨i,hi,e⟩
      grind)
    have := OrderedRing.mul_nonneg hc hr
    grind

end MathematicalInvention.PairBounds
