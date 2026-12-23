import Std

/-!
# Adaptive probes distinguishing a base run from individual changes

Each query can distinguish only a bounded number of changes on the
original run. The alternatives may elicit arbitrary adaptive behavior.
172.4 Replacement after erasing a color
https://github.com/SamMausberg/mathematical-invention/blob/main/tex/geometry/replacement/additions-after-runs.tex#L120 · grid:replace · FirstWire.lower
-/
namespace MathematicalInvention.FirstWire

variable {Q A X : Type}

inductive Reader (Q A : Type) : Nat → Type where
  | stop (result : Bool) : Reader Q A n
  | query (q : Q) (next : A → Reader Q A n) : Reader Q A (n+1)

def run (oracle : Q → A) : {n : Nat} → Reader Q A n → Bool
  | _, .stop b => b
  | _, .query q next => run oracle (next (oracle q))

theorem lower [DecidableEq A] (base : Q → A) (change : X → Q → A)
    (cap : Nat) {n : Nat} (r : Reader Q A n) (xs : List X)
    (small : ∀ q, (xs.filter fun i => decide (base q ≠ change i q)).length ≤ cap)
    (detect : ∀ i ∈ xs, run base r ≠ run (change i) r) :
    xs.length ≤ n * cap := by
  induction r generalizing xs with
  | stop b =>
    cases xs with
    | nil => simp
    | cons i xs => exact False.elim (detect i (by simp) rfl)
  | @query n q next ih =>
    let same := fun i => decide (base q = change i q)
    have remaining : (xs.filter same).length ≤ n * cap := by
      apply ih (base q)
      · intro p
        exact Nat.le_trans ((List.filter_sublist (p := same) (l := xs)).filter _).length_le (small p)
      · intro i hi
        obtain ⟨mem, ok⟩ := List.mem_filter.mp hi
        have eq : base q = change i q := of_decide_eq_true ok
        have h := detect i mem
        simp only [run, ← eq] at h
        exact h
    have split : (xs.filter same).length + (xs.filter fun i => !same i).length = xs.length := by
      clear remaining small detect
      induction xs with
      | nil => rfl
      | cons x xs ih => cases e : same x <;> simp [e] <;> omega
    have tested : (xs.filter fun i => !same i).length ≤ cap := by
      simpa [same] using small q
    rw [Nat.succ_mul]
    omega

end MathematicalInvention.FirstWire
