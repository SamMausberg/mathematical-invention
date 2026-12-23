import Std

/-!
# Optimal mixtures of grids on a doubling interval

A jump of size v i costs probability mass v i * w i, where w i is
the reciprocal grid size. The cumulative cost at the last stage is
twice the initial cost. Maximizing total mass avoids division.
92.2 Grid mixtures
https://github.com/SamMausberg/mathematical-invention/blob/main/tex/information/observations/prior-substitution.tex#L50 · substitution:mixtures · GridLottery.optimal
-/

open Std Lean.Grind

namespace MathematicalInvention.GridLottery

variable {R : Type} [CommRing R]

def total (v : Nat → R) : Nat → R
  | 0 => 0
  | n+1 => total v n + v n

def cost (n : Nat) (v : Nat → R) (i : Nat) := total v n + total v i

def mass (w v : Nat → R) (n : Nat) := total (fun i => w i * v i) n

def integral (w x : Nat → R) (n : Nat) :=
  total (fun i => (w i - w (i+1)) * x (i+1)) n

def jump (x : Nat → R) (i : Nat) := x (i+1) - x i

private theorem parts (w x : Nat → R) (n : Nat) :
    mass w (jump x) n + w 0 * x 0 = integral w x n + w n * x n := by
  unfold mass integral
  induction n with
  | zero => rfl
  | succ i ih =>
    rw [total, total, jump]
    grind

theorem profile (w x : Nat → R) (n : Nat)
    (hw : w 0 = 2 * w n) (hx : x n = 2 * x 0) :
    cost n (jump x) = x ∧ mass w (jump x) n = integral w x n := by
  have step (i : Nat) : total (jump x) i = x i - x 0 := by
    induction i with
    | zero => rw [total]; grind
    | succ i ih => rw [total, ih, jump]; grind
  constructor
  · funext i
    rw [cost, step, step]
    grind
  · have h := parts w x n
    rw [hw, hx] at h
    grind

variable [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

private theorem monotone (v : Nat → R) (n : Nat) (hv : ∀ i, i < n → 0 ≤ v i)
    (i : Nat) (hi : i ≤ n) : total v i ≤ total v n := by
  induction n with
  | zero => have : i = 0 := by omega
            rw [this]; exact le_refl _
  | succ n ih =>
    by_cases h : i ≤ n
    · have a := ih (fun j hj => hv j (by omega)) h
      have b := hv n (by omega)
      rw [total]
      grind
    · have : i = n+1 := by omega
      rw [this]; exact le_refl _

variable [DecidableLE R]

def cap (c : Nat → R) (i : Nat) := if c i ≤ 2 * c 0 then c i else 2 * c 0

/-- Any nonnegative mixture under a nondecreasing budget has mass at
most the weighted sum of the capped budgets. A mixture attaining the
bound is obtained directly from successive differences. -/
theorem optimal (w c : Nat → R) (n : Nat)
    (hw : w 0 = 2 * w n) (down : ∀ i, i < n → w (i+1) ≤ w i)
    (hc : 0 ≤ c 0) (up : ∀ i j, i ≤ j → j ≤ n → c i ≤ c j)
    (enough : 2 * c 0 ≤ c n) :
    (∀ i, i < n → 0 ≤ jump (cap c) i) ∧
    (∀ i, i ≤ n → cost n (jump (cap c)) i ≤ c i) ∧
    mass w (jump (cap c)) n = integral w (cap c) n ∧
    ∀ v, (∀ i, i < n → 0 ≤ v i) → (∀ i, i ≤ n → cost n v i ≤ c i) →
      mass w v n ≤ integral w (cap c) n := by
  have endpt : cap c n = 2 * cap c 0 := by
    unfold cap
    grind
  obtain ⟨eq, value⟩ := profile w (cap c) n hw endpt
  refine ⟨?_, ?_, value, ?_⟩
  · intro i hi
    have := up i (i+1) (by omega) hi
    unfold jump cap
    grind
  · intro i _
    rw [eq, cap]
    grind
  · intro v hv bound
    let x := cost n v
    have hx : x n = 2 * x 0 := by simp only [x, cost, total]; grind
    have vj : jump x = v := by
      funext i
      simp only [jump, x, cost, total]
      grind
    have sum := (profile w x n hw hx).2
    rw [vj] at sum
    have small (i : Nat) (hi : i ≤ n) : x i ≤ cap c i := by
      have a := bound 0 (Nat.zero_le _)
      have b := bound i hi
      have f := monotone v n hv i hi
      unfold cost at a b
      rw [total] at a
      unfold x cost cap
      grind
    have h (j : Nat) (hj : j ≤ n) : integral w x j ≤ integral w (cap c) j := by
      unfold integral
      induction j with
      | zero => exact le_refl _
      | succ j ih =>
        have a := ih (by omega)
        have b := down j hj
        have d := OrderedRing.mul_le_mul_of_nonneg_left (small (j+1) hj)
          (show 0 ≤ w j - w (j+1) by grind)
        rw [total, total]
        grind
    rw [sum]
    exact h n (Nat.le_refl _)

end MathematicalInvention.GridLottery
