import Std

/-!
# Covering a finite chain by histories

A price bound on each interval and a lower bound on pairs give
both sides of the minimax problem for arbitrary menu entries.
70.2 A finite chain
https://github.com/SamMausberg/mathematical-invention/blob/main/tex/routing/histories/history-choice.tex#L42 · foresight:chain · Menus.chain
70.4 Interval weights
https://github.com/SamMausberg/mathematical-invention/blob/main/tex/routing/histories/history-choice.tex#L97 · foresight:weights · Menus.balance
-/

open Std
namespace MathematicalInvention.Menus

/-- Two grid indices must select the same entry. -/
theorem collision (m : Nat) (f : Nat → Nat)
    (bound : ∀ i, i ≤ m → f i < m) :
    ∃ i j, i < j ∧ j ≤ m ∧ f i = f j := by
  induction m generalizing f with
  | zero => have := bound 0 (by omega); omega
  | succ m ih =>
    by_cases h : ∃ i, i ≤ m ∧ f i = f (m+1)
    · obtain ⟨i, hi, he⟩ := h
      exact ⟨i, m+1, by omega, by omega, he⟩
    let g (i : Nat) := if f i = m then f (m+1) else f i
    have ne (i) (hi : i ≤ m) : f i ≠ f (m+1) :=
      fun e => h ⟨i, hi, e⟩
    have small (i) (hi : i ≤ m) : g i < m := by
      have := bound i (by omega)
      have := bound (m+1) (by omega)
      have := ne i hi
      unfold g
      split <;> omega
    obtain ⟨i,j,hij,hj,eq⟩ := ih g small
    have := ne i (by omega)
    have := ne j hj
    refine ⟨i, j, hij, by omega, ?_⟩
    unfold g at eq
    split at eq <;> split at eq <;> omega

/-- The two geometric inputs use one history at a time. No
regularity or attainment of individual price functions is needed. -/
theorem chain {X P : Type} [LE P] [LT P] [IsLinearOrder P] [LawfulOrderLT P]
    (D m : Nat) (hm : 0 < m) (cost : Nat → X → P) (K : P)
    (window : ∀ a, ∃ x, ∀ i, i ≤ D → a ≤ i → i ≤ a + D/m → cost i x ≤ K)
    (pair : ∀ i j, j ≤ D → i + D/m ≤ j →
      ∀ x, K ≤ cost i x ∨ K ≤ cost j x) :
    (∃ menu : Fin m → X, ∀ i, i ≤ D → ∃ u, cost i (menu u) ≤ K) ∧
    (∀ menu : Fin m → X, ∃ i, i ≤ D ∧ ∀ u, K ≤ cost i (menu u)) := by
  let s := D/m
  constructor
  · obtain ⟨choose,hchoose⟩ := Classical.axiomOfChoice window
    refine ⟨fun u => choose (u.val*(s+1)), fun i hi => ?_⟩
    have hD : D < m*(s+1) := by
      rw [Nat.mul_add, Nat.mul_one]
      have := Nat.mod_add_div D m
      have := Nat.mod_lt D hm
      unfold s
      omega
    have lt : i/(s+1) < m := (Nat.div_lt_iff_lt_mul (show 0 < s+1 from Nat.succ_pos s)).mpr (by omega)
    refine ⟨⟨i/(s+1),lt⟩, hchoose _ _ hi ?_ ?_⟩
    · exact Nat.div_mul_le_self i (s+1)
    · dsimp only
      rw [Nat.mul_comm]
      have := Nat.mod_add_div i (s+1)
      have := Nat.mod_lt i (show 0 < s+1 from Nat.succ_pos s)
      change i ≤ _ + s
      omega
  · intro menu
    apply Classical.byContradiction
    intro bad
    have cheap (i : Nat) : ∃ u : Fin m, i ≤ D → ¬ K ≤ cost i (menu u) := by
      by_cases hi : i ≤ D
      · apply Classical.byContradiction
        intro none
        apply bad
        refine ⟨i,hi,fun u => ?_⟩
        apply Classical.byContradiction
        intro h
        exact none ⟨u,fun _ => h⟩
      · exact ⟨⟨0,hm⟩,fun h => (hi h).elim⟩
    obtain ⟨pick,hpick⟩ := Classical.axiomOfChoice cheap
    obtain ⟨i,j,hij,hj,e⟩ := collision m (fun k => (pick (k*s)).val)
      (fun _ _ => Fin.isLt _)
    have bound : j*s ≤ D :=
      Nat.le_trans (Nat.mul_le_mul_right s hj) (Nat.mul_div_le D m)
    have dist : i*s + s ≤ j*s := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ hij
    have same : pick (i*s) = pick (j*s) := Fin.ext e
    have left := hpick (i*s) (Nat.le_trans (Nat.mul_le_mul_right s (Nat.le_of_lt hij)) bound)
    rw [same] at left
    exact hpick (j*s) bound ((pair _ _ bound dist _).resolve_left left)

/-- Weighted membership in the first q intervals of size r
starting at o, with weight w k on interval k. -/
def cover (q r o : Nat) (w : Nat → Nat) (i : Nat) :=
  ((List.range q).map fun k =>
    if o + k*r ≤ i ∧ i < o + (k+1)*r then w k else 0).sum

theorem cover_eq (q r o : Nat) (hr : 0 < r) (w : Nat → Nat) (i : Nat) :
    cover q r o w i =
    if o ≤ i ∧ (i-o)/r < q then w ((i-o)/r) else 0 := by
  induction q with
  | zero => simp [cover]
  | succ q ih =>
    have step : cover (q+1) r o w i = cover q r o w i +
        (if o+q*r ≤ i ∧ i < o+(q+1)*r then w q else 0) := by
      simp [cover, List.range_succ]
    rw [step, ih]
    have low := Nat.le_div_iff_mul_le (x := q) (y := i-o) hr
    have high := Nat.div_lt_iff_lt_mul (x := i-o) (y := q+1) hr
    by_cases eq : (i-o)/r = q
    · rw [eq]
      split <;> split <;> split <;> omega
    · split <;> split <;> split <;> omega

/-- Multiplying window weights by residue multiplicities gives
a constant mass at every index of the finite chain. -/
theorem balance (q r t i : Nat) (ht : t < r) (hi : i < q*r+t) :
    (cover q r 0 (fun k => q-k) i + cover q r t (fun k => k+1) i) *
      (if i%r < t then q+1 else q) = q*(q+1) := by
  have hr : 0 < r := by omega
  rw [cover_eq _ _ _ hr, cover_eq _ _ _ hr, Nat.sub_zero]
  have decomp := Nat.mod_add_div i r
  rw [Nat.mul_comm] at decomp
  have rem := Nat.mod_lt i hr
  have max : i / r < q+1 := by
    apply (Nat.div_lt_iff_lt_mul hr).mpr
    rw [Nat.add_mul, Nat.one_mul]
    omega
  by_cases h : i%r < t
  · rw [if_pos h]
    suffices tot :
        (if 0 ≤ i ∧ i/r < q then q-i/r else 0) +
        (if t ≤ i ∧ (i-t)/r < q then (i-t)/r+1 else 0) = q by rw [tot]
    by_cases small : i < t
    · have := Nat.div_eq_of_lt (show i < r by omega)
      split <;> split <;> omega
    · have a : (i-t)/r < i/r := (Nat.div_lt_iff_lt_mul hr).mpr (by omega)
      have b : i/r ≤ (i-t)/r+1 := by
        have hlt : i/r < (i-t)/r+2 := by
          apply (Nat.div_lt_iff_lt_mul hr).mpr
          have lt := Nat.mod_lt (i-t) hr
          have e := Nat.mod_add_div (i-t) r
          rw [Nat.mul_comm] at e
          rw [Nat.add_mul, Nat.two_mul]
          omega
        omega
      split <;> split <;> omega
  · rw [if_neg h]
    have eq : (i-t)/r = i/r := Nat.div_eq_of_lt_le (by omega)
      (by rw [Nat.add_mul, Nat.one_mul]; omega)
    have l : i/r < q := by
      by_cases e : i/r = q
      · rw [e] at decomp
        omega
      · omega
    rw [eq, if_pos (show 0 ≤ i ∧ i/r < q from ⟨Nat.zero_le _,l⟩),
        if_pos (show t ≤ i ∧ i/r < q from ⟨by omega,l⟩)]
    rw [show q-i/r+(i/r+1) = q+1 by omega, Nat.mul_comm]

end MathematicalInvention.Menus
