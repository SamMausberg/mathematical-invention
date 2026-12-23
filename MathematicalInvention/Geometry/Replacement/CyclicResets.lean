import Std

/-!
# Locating resets and recovering contributions

A reset may keep any subcollection of the old and incoming generators.
It emits both records. Other steps emit nothing and keep the union.
189.1 Descending intervals
https://github.com/SamMausberg/mathematical-invention/blob/main/tex/geometry/replacement/cyclic-omissions.tex#L8 · grid:cycles · Resets.recover
-/
namespace MathematicalInvention.Resets

variable (rank lo hi : Nat → Nat)
    (up : ∀ i j, i < j → rank i ≤ rank j)
    (down : ∀ i j, i < j → hi j < lo i)
    (interval : ∀ i, lo i ≤ hi i)

include up down in
theorem passed {i j : Nat} (ij : i < j) (found : lo i ≤ rank i) :
    hi j < rank j := by
  have := up i j ij
  have := down i j ij
  omega

include up down interval in
theorem monotone {i j : Nat} (ij : i < j) (found : lo i ≤ rank i) :
    lo j ≤ rank j :=
  Nat.le_trans (interval j) (Nat.le_of_lt (passed rank lo hi up down ij found))

include up down in
theorem locate {i j : Nat} (first : lo i ≤ rank i)
    (earlier : ∀ k, k < i → rank k < lo k)
    (hit : lo j ≤ rank j ∧ rank j ≤ hi j) : i = j := by
  rcases Nat.lt_trichotomy i j with a | a | a
  · have := passed rank lo hi up down a first
    omega
  · exact a
  · have := earlier j a
    omega

variable {X : Type}

inductive Merge : (X → Prop) → (X → Prop) → (X → Prop) → Prop where
  | init : Merge (fun _ => False) (fun _ => False) (fun _ => False)
  | keep {a u saved : X → Prop} (b : X → Prop) :
      Merge a u saved →
      Merge (fun x => a x ∨ b x) (fun x => u x ∨ b x) saved
  | reset {a u saved : X → Prop} (b r : X → Prop) :
      Merge a u saved → (∀ x, r x → u x ∨ b x) →
      Merge (fun x => a x ∨ b x) r (fun x => saved x ∨ u x ∨ b x)

theorem recover {a u saved : X → Prop} (steps : Merge a u saved) (x : X) :
    a x ↔ saved x ∨ u x := by
  induction steps with
  | init => simp
  | keep b h ih => simp only [ih, or_assoc]
  | reset b r h sub ih =>
    have := sub x
    simp only [ih]
    grind

end MathematicalInvention.Resets
