import Std

/-!
# Replacing adaptive readings by a fixed tuple

All possible observations are listed with repetitions. No assumptions
are made about which replies occur together on actual inputs.
181.1 Joint preparation
https://github.com/SamMausberg/mathematical-invention/blob/main/tex/reuse/joint-preparation.tex#L13 · read:joint · Observations.compile
-/
namespace MathematicalInvention.Observations

inductive Tree (Q A Y : Type) : Nat → Type where
  | stop (y : Y) : Tree Q A Y n
  | ask (q : Q) (next : A → Tree Q A Y n) : Tree Q A Y (n+1)

variable {Q A Y : Type}

def run (x : Q → A) : {n : Nat} → Tree Q A Y n → Y
  | _, .stop y => y
  | _, .ask q next => run x (next (x q))

def marks (alphabet : List A) : {n : Nat} → Tree Q A Y n → List Q
  | _, .stop _ => []
  | _, .ask q next => q :: alphabet.flatMap (fun a => marks alphabet (next a))

def bound (b : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => 1 + b * bound b n

theorem sumLimit (xs : List A) (f : A → List Q) (k : Nat)
    (small : ∀ a, (f a).length ≤ k) :
    (xs.flatMap f).length ≤ xs.length * k := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    have := small a
    omega

theorem compile (alphabet : List A) (all : ∀ a, a ∈ alphabet)
    {n : Nat} (t : Tree Q A Y n) :
    (marks alphabet t).length ≤ bound alphabet.length n ∧
    ∀ x y, (∀ q ∈ marks alphabet t, x q = y q) → run x t = run y t := by
  induction t with
  | stop y => exact ⟨Nat.zero_le _, fun _ _ _ => rfl⟩
  | @ask n q next ih =>
    constructor
    · have h := sumLimit alphabet (fun a => marks alphabet (next a))
        (bound alphabet.length n) (fun a => (ih a).1)
      simp only [marks, List.length_cons, bound]
      omega
    · intro x y eq
      have h := eq q (by simp [marks])
      simp only [run, ← h]
      apply (ih (x q)).2
      intro p hp
      apply eq
      rw [marks]
      exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨_, all (x q), hp⟩)

end MathematicalInvention.Observations
