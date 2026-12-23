import MathematicalInvention.Circuits.Addition.MatchingTables

/-!
# Pair sums with all tree messages fixed

The remaining trees act in order by permutations of a link color.
Closing the chain at a tree carrying a known sum makes the fibres of
the first tree translates, even if its matching was initially unknown.
98.4 Fixed messages
https://github.com/SamMausberg/mathematical-invention/blob/main/tex/circuits/prediction/off-promise-extension.tex#L120 · colors:fibre · FixedMessages.fibre
-/

namespace MathematicalInvention.FixedMessages

open MatchingTables

variable {C : Type} {o : C} {add : C → C → C}

theorem cancel (h : BooleanLaw o add) (x y : C) : add x (add x y) = y := by
  rw [← h.assoc, h.square, h.comm, h.unit]

def thread : List (C → C) → C → C
  | [], x => x
  | f :: fs, x => thread fs (f x)

def reversible (fs : List (C → C)) :=
  ∀ f ∈ fs, ∀ x y, f x = f y → x = y

theorem injective (fs : List (C → C)) (h : reversible fs)
    (x y : C) (eq : thread fs x = thread fs y) : x = y := by
  induction fs generalizing x y with
  | nil => exact eq
  | cons f fs ih =>
    exact h f (by simp) x y (ih (fun g hg => h g (by simp [hg])) _ _ eq)

/-- P matches the two slots at a prescribed value of the first exit.
The chosen color y occurs once there and once in the sum tree.
All positions except the final link are paired. -/
theorem fibre (h : BooleanLaw o add) {W : Type} (exit : C → C → W)
    (latin : ∀ x y z, exit x y = exit x z → y = z)
    (P : C → C) (v : W) (fixed : ∀ x, exit x (P x) = v)
    (fs : List (C → C)) (rev : reversible fs) (c answer : C)
    (legal : ∀ y, thread fs (add c (add (P y) y)) = answer) :
    ∀ x y, exit x y = v ↔ add x y = P o := by
  have common (x : C) : add x (P x) = P o := by
    have e := injective fs rev _ _ ((legal x).trans (legal o).symm)
    rw [h.unit] at e
    have e' := congrArg (add c) e
    rw [cancel h, cancel h, h.comm] at e'
    exact e'
  intro x y
  constructor
  · intro eq
    rw [latin x y (P x) (eq.trans (fixed x).symm)]
    exact common x
  · intro eq
    have same := congrArg (add x) (eq.trans (common x).symm)
    rw [cancel h, cancel h] at same
    rw [same, fixed]

/-- Separation of the two variables forces an affine intervening map. -/
theorem affine (h : BooleanLaw o add) (F a b c d : C → C)
    (ha : ∀ u, ∃ x, a x = u) (hb : ∀ v, ∃ y, b y = v)
    (repeatTest : ∀ x y, add (F (add (a x) (b y))) (c x) = d y)
    (u v : C) :
    F (add u v) = add (F u) (add (F o) (F v)) := by
  obtain ⟨x, rfl⟩ := ha u
  obtain ⟨y, rfl⟩ := hb v
  obtain ⟨i, hi⟩ := ha o
  obtain ⟨j, hj⟩ := hb o
  have eq (p q : C) : F (add (a p) (b q)) = add (c p) (d q) := by
    rw [← repeatTest p q, h.comm _ (c p), cancel h]
  have ex := eq x j
  have ey := eq i y
  have ez := eq i j
  rw [hj, h.unit] at ex
  rw [hi, h.comm o, h.unit] at ey
  rw [hi, hj, h.unit] at ez
  rw [eq, ex, ey, ez, h.assoc (c i), ← h.assoc (d j), h.comm (d j) (c i),
    h.assoc (c i), cancel h, h.assoc, cancel h]

end MathematicalInvention.FixedMessages
