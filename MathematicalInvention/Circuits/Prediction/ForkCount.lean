import Std

/-!
# Marked joins and an unaffected input

Each tree contributes the number of its own inputs less one, truncated
at zero. A tree of size at least three is uncontrolled if no single
earlier message can reach every input leg through empty trees alone.
98.1 An uncontrolled tree
https://github.com/SamMausberg/mathematical-invention/blob/main/tex/circuits/prediction/off-promise-extension.tex#L10 · colors:count · ForkCount.unaffected
-/

namespace MathematicalInvention.ForkCount

structure Tree where
  own : Nat
  controlled : Bool

def tally (f : Tree → Nat) (ts : List Tree) := (ts.map f).sum

def joins (t : Tree) := t.own - 1

def empty (t : Tree) := if t.own = 0 then 1 else 0

def large (t : Tree) := if 3 ≤ t.own then 1 else 0

def legs (t : Tree) := if 3 ≤ t.own then t.own else 0

theorem marked (ts : List Tree) :
    tally Tree.own ts + tally empty ts = tally joins ts + ts.length := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [tally, List.map_cons, List.sum_cons, List.length_cons, joins, empty] at *
    split <;> omega

theorem excess (ts : List Tree) :
    tally Tree.own ts + 2 * tally empty ts + 2 * tally large ts ≤
      2 * ts.length + tally legs ts := by
  induction ts with
  | nil => decide
  | cons t ts ih =>
    simp only [tally, List.map_cons, List.sum_cons, List.length_cons, large, empty, legs] at *
    grind

/-- Charge the last edge into each controlled leg to one chosen
sender or an empty tree. Each sender has two free uses. All further
uses together cost at most s minus the number of forks. -/
theorem unaffected (ts : List Tree) (s b : Nat)
    (trees : ts.length = b + 1) (forks : b ≤ s)
    (size : b + s + 2 < tally Tree.own ts)
    (charged : tally (fun t => if t.controlled then legs t else 0) ts ≤
      2 * (tally large ts + tally empty ts) + (s - b)) :
    ∃ t ∈ ts, 3 ≤ t.own ∧ t.controlled = false := by
  apply Classical.byContradiction
  intro none
  have all : ts.map (fun t => if t.controlled then legs t else 0) = ts.map legs := by
    apply List.map_congr_left
    intro t ht
    cases h : t.controlled with
    | true => simp
    | false =>
      have small : ¬ 3 ≤ t.own := fun h3 => none ⟨t, ht, h3, h⟩
      simp [legs, small]
  unfold tally at charged
  rw [all] at charged
  have exp := excess ts
  unfold tally at exp size
  omega

end MathematicalInvention.ForkCount
