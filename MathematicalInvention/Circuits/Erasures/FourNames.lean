import Std

/-!
# Identifying an operation on four colors

The name of the neutral color is fixed. Symmetry and injective
rows suffice. The sum of the other three names determines all
six entries above and on the remaining diagonal.
109.8 One query
https://github.com/SamMausberg/mathematical-invention/blob/main/tex/circuits/erasures/off-promise-answers.tex#L180 · rules:abcd · FourNames.identify
-/

namespace MathematicalInvention.FourNames

inductive Color where
  | a | b | c | d
deriving DecidableEq

open Color

def table (p q r s t u : Color) : Color → Color → Color
  | a, x | x, a => x
  | b, b => p
  | b, c | c, b => q
  | b, d | d, b => r
  | c, c => s
  | c, d | d, c => t
  | d, d => u

def distinct (w x y z : Color) : Prop :=
  w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z

instance (w x y z : Color) : Decidable (distinct w x y z) := by
  unfold distinct
  infer_instance

def operation : Color → Color → Color → Color
  | a => table a d c a b a
  | b => table a d c b a b
  | c => table c d a a b c
  | d => table d a c d b a

private def colors (P : Color → Prop) := P a ∧ P b ∧ P c ∧ P d

private instance (P : Color → Prop) [∀ x, Decidable (P x)] :
    Decidable (colors P) := by unfold colors; infer_instance

private theorem all {P : Color → Prop} (h : colors P) : ∀ x, P x
  | a => h.1
  | b => h.2.1
  | c => h.2.2.1
  | d => h.2.2.2

set_option maxHeartbeats 1000000 in
private theorem rows : colors fun p => colors fun q => colors fun r =>
    colors fun s => colors fun t => colors fun u =>
      distinct b p q r → distinct c q s t → distinct d r t u →
      let op := operation (table p q r s t u q d)
      p = op b b ∧ q = op b c ∧ r = op b d ∧ s = op c c ∧ t = op c d ∧ u = op d d := by
  decide +kernel

theorem identify (f : Color → Color → Color) (unit : ∀ x, f a x = x)
    (comm : ∀ x y, f x y = f y x) (latin : ∀ x, Function.Injective (f x)) :
    f = operation (f (f b c) d) := by
  have row (x) : distinct (f x a) (f x b) (f x c) (f x d) :=
    ⟨fun h => Color.noConfusion (latin x h), fun h => Color.noConfusion (latin x h),
     fun h => Color.noConfusion (latin x h), fun h => Color.noConfusion (latin x h),
     fun h => Color.noConfusion (latin x h), fun h => Color.noConfusion (latin x h)⟩
  have rb := row b
  have rc := row c
  have rd := row d
  rw [comm b a, unit] at rb
  rw [comm c a, unit, comm c b] at rc
  rw [comm d a, unit, comm d b, comm d c] at rd
  have eq : table (f b b) (f b c) (f b d) (f c c) (f c d) (f d d) = f := by
    funext x y
    cases x <;> cases y <;> simp [table, unit, comm _ a, comm c b, comm d b, comm d c]
  have e := all (all (all (all (all (all rows _) _) _) _) _) _ rb rc rd
  dsimp only at e
  rw [eq] at e
  apply eq.symm.trans
  obtain ⟨p, q, r, s, t, u⟩ := e
  generalize f (f b c) d = z at *
  cases z <;> simp only [operation, table] at p q r s t u ⊢ <;> rw [p, q, r, s, t, u]

end MathematicalInvention.FourNames
