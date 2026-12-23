import Std

/-!
# Factorization at one frequency

A boundary row b, a set of comparison columns and the equations bU = b,
UW = 0. The list indexes the channels in each scalar product.
50.19 Common factor
https://github.com/SamMausberg/mathematical-invention/blob/main/tex/routing/comparisons/comparison-rank.tex#L6 · routing:factor · ComparisonRank.factorization_iff
50.20 Active channels
https://github.com/SamMausberg/mathematical-invention/blob/main/tex/routing/comparisons/comparison-rank.tex#L17 · routing:active · ComparisonRank.squares_iff
-/

open Lean.Grind
namespace MathematicalInvention.ComparisonRank

variable {ι R : Type} [Field R]

def dot (l : List ι) (x y : ι → R) : R :=
  (l.map fun i => x i * y i).sum

def Multiple (b r : ι → R) : Prop := ∃ a, ∀ j, r j = a * b j

def Admissible (l : List ι) (b : ι → R) (W : (ι → R) → Prop)
    (U : ι → ι → R) : Prop :=
  (∀ j, dot l b (fun i => U i j) = b j) ∧
  (∀ i w, W w → dot l (U i) w = 0)

private theorem right_sum (l : List ι) (b p t : ι → R) (a c : R) :
    dot l b (fun i => p i * a + t i * c) = dot l b p * a + dot l b t * c := by
  induction l with
  | nil => simp [dot]; grind
  | cons i l ih =>
    simp only [dot, List.map_cons, List.sum_cons] at *
    rw [ih]
    grind

private theorem left_sum (l : List ι) (b r w : ι → R) (a c : R) :
    dot l (fun j => a * b j + c * r j) w = a * dot l b w + c * dot l r w := by
  induction l with
  | nil => simp [dot]; grind
  | cons i l ih =>
    simp only [dot, List.map_cons, List.sum_cons] at *
    rw [ih]
    grind

/-- A right inverse and a normalized null vector witness that the
boundary has rank one and at least two channels. -/
private theorem with_witnesses (l : List ι) (b p t : ι → R) (i : ι)
    (hp : dot l b p = 1) (ht : dot l b t = 0) (hi : t i = 1)
    (W : (ι → R) → Prop) (closed : ∀ w, W w → dot l b w = 0) :
    (∀ U, Admissible l b W U → ∃ k : ι → R, ∀ h j, U h j = k h * b j) ↔
    ∀ r, (∀ w, W w → dot l r w = 0) → Multiple b r := by
  constructor
  · intro all r hr
    let U := fun h j => p h * b j + t h * r j
    have ok : Admissible l b W U := by
      constructor
      · intro j
        dsimp [U]
        rw [right_sum, hp, ht]
        grind
      · intro h w hw
        dsimp [U]
        rw [left_sum, closed w hw, hr w hw]
        grind
    obtain ⟨k, hk⟩ := all U ok
    refine ⟨k i - p i, fun j => ?_⟩
    have eq := hk i j
    dsimp [U] at eq
    rw [hi] at eq
    grind
  · intro rows U ok
    have h := fun i => rows (U i) (ok.2 i)
    exact ⟨fun i => Classical.choose (h i), fun i => Classical.choose_spec (h i)⟩

private theorem point_mass [DecidableEq ι] (l : List ι) (hl : l.Nodup)
    (b : ι → R) (i : ι) (a : R) :
    dot l b (fun j => if j = i then a else 0) = if i ∈ l then b i * a else 0 := by
  induction l with
  | nil => simp [dot]
  | cons j l ih =>
    obtain ⟨out, nd⟩ := List.nodup_cons.mp hl
    have h := ih nd
    simp only [dot, List.map_cons, List.sum_cons, List.mem_cons] at *
    rw [h]
    by_cases eq : j = i
    · subst j
      simp only [if_neg out, true_or, ↓reduceIte]
      grind
    · simp only [if_neg eq]
      grind

/-- At a nonzero boundary row on at least two channels, every admissible
matrix has a common factor exactly when the annihilator is one-dimensional. -/
theorem factorization_iff (l : List ι) (hl : l.Nodup) (full : ∀ j, j ∈ l)
    (b : ι → R) (o i : ι) (ne : i ≠ o) (ho : b o ≠ 0)
    (W : (ι → R) → Prop) (closed : ∀ w, W w → dot l b w = 0) :
    (∀ U, Admissible l b W U → ∃ k : ι → R, ∀ h j, U h j = k h * b j) ↔
    ∀ r, (∀ w, W w → dot l r w = 0) → Multiple b r := by
  classical
  let p := fun j => if j = o then (b o)⁻¹ else 0
  let e := fun j => if j = i then (1 : R) else 0
  let t := fun j => e j * 1 + p j * (-b i)
  have hp : dot l b p = 1 := by
    dsimp [p]
    rw [point_mass l hl, if_pos (full o), Field.mul_inv_cancel ho]
  have ht : dot l b t = 0 := by
    dsimp [t]
    rw [right_sum, hp]
    dsimp [e]
    rw [point_mass l hl, if_pos (full i)]
    grind
  have hi : t i = 1 := by
    simp only [t, p, e, if_neg ne]
    grind
  exact with_witnesses l b p t i hp ht hi W closed

/-- Reachability using only channels with nonzero boundary. -/
inductive Reach (b : ι → R) (E : ι → ι → Prop) (o : ι) : ι → Prop where
  | start : b o ≠ 0 → Reach b E o o
  | step {i j} : Reach b E o i → E i j → b j ≠ 0 → Reach b E o j

def Squares (E : ι → ι → Prop) (b r : ι → R) :=
  ∀ i j, E i j → r i * b j = r j * b i

private theorem active {b : ι → R} {E : ι → ι → Prop} {o i : ι}
    (h : Reach b E o i) : b i ≠ 0 := by
  cases h with
  | start h => exact h
  | step _ _ h => exact h

private theorem cancel {a x y : R} (ha : a ≠ 0) (h : x * a = y * a) : x = y := by
  have hi := Field.mul_inv_cancel ha
  grind

/-- The induced graph on the support must be connected, and every
remaining channel needs a neighbour in the support. -/
theorem squares_iff (E : ι → ι → Prop) (symm : ∀ i j, E i j → E j i)
    (b : ι → R) (o : ι) (ho : b o ≠ 0) :
    (∀ r, Squares E b r → Multiple b r) ↔
      (∀ i, b i ≠ 0 → Reach b E o i) ∧
      (∀ i, b i = 0 → ∃ j, E i j ∧ b j ≠ 0) := by
  classical
  constructor
  · intro all
    constructor
    · let r := fun i => if Reach b E o i then b i else 0
      have ok : Squares E b r := by
        intro i j e
        dsimp [r]
        split <;> split
        · grind
        · next hi hj =>
            have hz : b j = 0 := Classical.byContradiction fun h => hj (.step hi e h)
            grind
        · next hi hj =>
            have hz : b i = 0 := Classical.byContradiction fun h => hi (.step hj (symm _ _ e) h)
            grind
        · grind
      obtain ⟨a, ha⟩ := all r ok
      have h := ha o
      simp only [r, if_pos (Reach.start ho)] at h
      have one : a = 1 := cancel ho (by grind)
      intro i hi
      by_cases hr : Reach b E o i
      · exact hr
      have hh := ha i
      simp only [r, if_neg hr] at hh
      grind
    · intro i hi
      apply Classical.byContradiction
      intro no
      have hz (j : ι) (e : E i j) : b j = 0 :=
        Classical.byContradiction fun h => no ⟨j,e,h⟩
      let r : ι → R := fun j => if j = i then 1 else 0
      have ok : Squares E b r := by
        intro j k e
        dsimp [r]
        by_cases hj : j = i
        · subst j
          have := hz k e
          grind
        by_cases hk : k = i
        · subst k
          have := hz j (symm _ _ e)
          grind
        grind
      obtain ⟨a, ha⟩ := all r ok
      have h := ha i
      simp only [r, if_pos rfl] at h
      have hz' : (1 : R) = 0 := by grind
      exact ho (by grind)
  · rintro ⟨conn,dom⟩ r ok
    let a := r o * (b o)⁻¹
    have along (i) (h : Reach b E o i) : r i = a * b i := by
      induction h with
      | start _ =>
        have := Field.mul_inv_cancel ho
        dsimp [a]
        grind
      | @step j i hj e _ ih =>
        apply cancel (active hj)
        have := ok j i e
        grind
    refine ⟨a, fun i => ?_⟩
    by_cases hi : b i = 0
    · obtain ⟨j, e, hj⟩ := dom i hi
      apply cancel hj
      have := ok i j e
      grind
    exact along i (conn i hi)

end MathematicalInvention.ComparisonRank
