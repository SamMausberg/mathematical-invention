import Std

/-!
# Repeated-mask extraction
221.1 Repeating a witness
https://github.com/SamMausberg/mathematical-invention/blob/main/tex/masks/extraction/degree-doubling.tex#L7 · phase:extract · Doubling.eligible
-/
namespace MathematicalInvention.Doubling

variable {X S : Type}

theorem separated (m n : X → Prop) (u v : S)
    (clean : S → X → Prop)
    (traceM : ∀ x, m x ↔ clean u x)
    (traceN : ∀ x, n x ↔ clean v x)
    (different : ∃ x, ¬(m x ↔ n x)) : u ≠ v := by
  obtain ⟨x,h⟩ := different
  intro e
  subst v
  exact h ((traceM x).trans (traceN x).symm)

def phases : Nat → List Nat → Prop
  | _, [] => True
  | d, a :: t => d ≤ a ∧ phases (2*a) t

theorem geometric (l : List Nat) (m d : Nat)
    (h : phases d l) (pos : 0 < d) :
    d * (l.map (fun a => m / a)).sum ≤ 2*m := by
  induction l generalizing d with
  | nil => simp
  | cons a t ih =>
    rw [phases] at h
    have p := h.1
    have r := ih (2*a) h.2 (by omega)
    rw [Nat.mul_assoc] at r
    rw [List.map_cons,List.sum_cons]
    apply Nat.le_trans (Nat.mul_le_mul_right _ p)
    rw [Nat.mul_add]
    have f := Nat.mul_div_le m a
    omega

theorem eligible (l : List Nat) (m d : Nat) (h : phases (d/2+1) l) :
    d * (l.map (fun a => m / a)).sum ≤ 4*m := by
  have g := geometric l m _ h (by omega)
  have q : d ≤ 2*(d/2+1) := by omega
  apply Nat.le_trans (Nat.mul_le_mul_right _ q)
  rw [Nat.mul_assoc]
  omega

end MathematicalInvention.Doubling
