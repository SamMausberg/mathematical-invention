import MathematicalInvention.Circuits.Erasures.QuotientQueries

/-!
# Correcting a sequence of blocks by adjacent exchanges

The discrepancies lie in L. The allowed transfers meet every
class modulo H. At each link a transfer subtracts a vector on
the left and adds exactly that vector on the right.
109.1 Prescribing block sums
https://github.com/SamMausberg/mathematical-invention/blob/main/tex/circuits/erasures/off-promise-answers.tex#L15 · rules:exchange · BlockExchange.correct
-/

namespace MathematicalInvention.BlockExchange

open QuotientQueries

variable {C : Type}

def total : List (Vec C) → Vec C
  | [] => fun _ => 0
  | x :: xs => plus x (total xs)

/-- A legal simultaneous choice of one transfer at each adjacent link.
The first block is corrected before proceeding to the remaining list. -/
inductive Sweep (allowed : Vec C → Prop) : List (Vec C) → List (Vec C) → Prop where
  | empty : Sweep allowed [] []
  | last (x) : Sweep allowed [x] [x]
  | step {z x y xs ys} : allowed z → Sweep allowed (plus y z :: xs) ys →
      Sweep allowed (x :: y :: xs) (sub x z :: ys)

theorem conserved {allowed : Vec C → Prop} {xs ys}
    (steps : Sweep allowed xs ys) : total xs = total ys := by
  induction steps with
  | empty | last => rfl
  | step _ _ ih =>
    simp only [total] at ih ⊢
    rw [← ih]
    funext j
    simp only [plus, sub]
    omega

theorem correct (L H : Subgroup C) (allowed : Vec C → Prop)
    (cover : ∀ x, L.mem x → ∃ z, allowed z ∧ L.mem z ∧ H.mem (sub x z))
    (xs : List (Vec C)) (mass : ∀ x ∈ xs, L.mem x) (sum : H.mem (total xs)) :
    ∃ ys, Sweep allowed xs ys ∧ (∀ y ∈ ys, H.mem y) ∧ total ys = total xs := by
  cases xs with
  | nil => exact ⟨[], .empty, by simp, rfl⟩
  | cons x xs =>
    cases xs with
    | nil =>
      have eq : total [x] = x := by funext j; simp [total, plus]
      rw [eq] at sum
      exact ⟨[x], .last _, by simpa using sum, rfl⟩
    | cons y tail =>
      obtain ⟨z, ok, mz, done⟩ := cover x (mass x (by simp))
      have next : L.mem (plus y z) := by
        have e : plus y z = sub y (sub (fun _ => 0) z) := by
          funext j; simp [plus, sub]
        rw [e]
        exact L.diff (mass y (by simp)) (L.diff L.zero mz)
      have balance : H.mem (total (plus y z :: tail)) := by
        have e : total (plus y z :: tail) = sub (total (x :: y :: tail)) (sub x z) := by
          funext j
          simp only [total, plus, sub]
          omega
        rw [e]
        exact H.diff sum done
      obtain ⟨ys, steps, good, _⟩ := correct L H allowed cover (plus y z :: tail) (by
        intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact next
        · exact mass v (by simp [hv])) balance
      have s := Sweep.step ok steps (x := x)
      refine ⟨_, s, ?_, (conserved s).symm⟩
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact done
      · exact good v hv
termination_by xs.length
decreasing_by simp_all

end MathematicalInvention.BlockExchange
