import Std

/-!
# Observable functions under all allowed schedules
241.2 Schedules and continuation
https://github.com/SamMausberg/mathematical-invention/blob/main/tex/reading/operations/semilattice-orders.tex#L120 · joinorder:schedule · JoinSchedule.criterion
-/
namespace MathematicalInvention.JoinSchedule

variable {S X A : Type}

def run (step : S → X → S) (p : S) (w : List X) := w.foldl step p

def Safe (step : S → X → S) (allowed : S → X → S → Prop) (f : S → A) :=
  ∀ p x q, allowed p x q → ∀ z : List X, f (run step (step p x) z) = f (run step q z)

/-- One actual schedule can use a different allowed table at each step. -/
inductive Trace (step : S → X → S) (allowed : S → X → S → Prop) (zero : S) :
    List (S → X → S) → S → S → Prop
  | start : Trace step allowed zero [] zero zero
  | next {ts : List (S → X → S)} {p y : S} {t : S → X → S} (x : X) :
      Trace step allowed zero ts p y →
      (∀ a b, allowed a b (t a b)) →
      Trace step allowed zero (t :: ts) (t p x) (step y x)

theorem invariant {step : S → X → S} {allowed : S → X → S → Prop}
    {zero : S} {f : S → A} (safe : Safe step allowed f)
    {ts : List (S → X → S)} {p y : S} (h : Trace step allowed zero ts p y) :
    ∀ z, f (run step y z) = f (run step p z) := by
  induction h with
  | start => intro; rfl
  | next x _ ok ih =>
    intro z
    exact Eq.trans (ih (x :: z)) (safe _ _ _ (ok _ _) z)

theorem append {step : S → X → S} {allowed : S → X → S → Prop}
    {zero : S} (ordinary : ∀ a b, allowed a b (step a b))
    {ts : List (S → X → S)} {p y : S} (h : Trace step allowed zero ts p y)
    (z : List X) :
    Trace step allowed zero (List.replicate z.length step ++ ts)
      (run step p z) (run step y z) := by
  induction z generalizing ts p y with
  | nil => exact h
  | cons a l ih =>
    have ht := ih (Trace.next a h ordinary)
    rw [List.length_cons, List.replicate_succ', List.append_assoc]
    exact ht

/-- Equal-length ordinary words reach every name. A blank fixes it.
The finite join case takes the ordinary step to be join with a mark. -/
theorem criterion (step : S → X → S) (allowed : S → X → S → Prop)
    (zero : S) (blank : X) (f : S → A) (id : ∀ q, step q blank = q)
    (ordinary : ∀ a b, allowed a b (step a b))
    (length : Nat) (reach : ∀ a, ∃ w, List.length w = length ∧ run step zero w = a) :
    Safe step allowed f ↔
      ∀ ts p y y', Trace step allowed zero ts p y → Trace step allowed zero ts p y' →
        f y = f y' := by
  classical
  constructor
  · intro hs ts p y y' h k
    exact Eq.trans (invariant hs h []) (invariant hs k []).symm
  · intro recover p x q ok z
    have base (a : S) : Trace step allowed zero (List.replicate length step) a a := by
      obtain ⟨w,hw,ha⟩ := reach a
      have r := append (zero := zero) ordinary Trace.start w
      rwa [hw, ha, List.append_nil] at r
    let t := fun a b => if a = p ∧ b = x then q else step a b
    have good : ∀ a b, allowed a b (t a b) := by
      intro a b
      unfold t
      split
      · next h => rw [h.1,h.2]; exact ok
      · exact ordinary a b
    have left := Trace.next x (base p) good
    have right := Trace.next blank (base q) good
    have ep : t p x = q := by simp [t]
    have eq : t q blank = q := by simp [t, id]
    rw [ep] at left
    rw [eq, id] at right
    exact recover _ _ _ _ (append ordinary left z) (append ordinary right z)

end MathematicalInvention.JoinSchedule
