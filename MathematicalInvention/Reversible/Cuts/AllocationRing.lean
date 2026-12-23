import Std

/-!
# Membership classes in a ring of exceptional allocations
244.2 Exceptional allocations
https://github.com/SamMausberg/mathematical-invention/blob/main/tex/reversible/cuts/sharp-inverse.tex#L27 · core:allocations · AllocationRing.membership
-/

namespace MathematicalInvention.AllocationRing

variable {A : Type}
structure Ring (R : (A → Prop) → Prop) : Prop where
  empty : R (fun _ => False)
  union : ∀ P Q, R P → R Q → R (fun x => P x ∨ Q x)
  diff : ∀ P Q, R P → R Q → R (fun x => P x ∧ ¬ Q x)

def Same (R : (A → Prop) → Prop) (x y : A) :=
  ∀ P, R P → (P x ↔ P y)

variable {R : (A → Prop) → Prop} (h : Ring R)
include h

theorem intersect (P Q : A → Prop) (hp : R P) (hq : R Q) :
    R (fun z => P z ∧ Q z) := by
  have h' := h.diff _ _ hp (h.diff _ _ hp hq)
  have e : (fun z => P z ∧ ¬ (P z ∧ ¬ Q z)) = (fun z => P z ∧ Q z) := by
    funext z
    exact propext ⟨fun a => ⟨a.1, Classical.byContradiction (fun b => a.2 ⟨a.1,b⟩)⟩,
      fun a => ⟨a.1,fun b => b.2 a.2⟩⟩
  rwa [e] at h'

theorem atom (all : List A) (covers : ∀ x, x ∈ all) (x : A)
    (active : ∃ P, R P ∧ P x) : R (Same R x) := by
  classical
  have shrink (l : List A) : ∃ P, R P ∧ P x ∧ ∀ y ∈ l, P y → Same R x y := by
    induction l with
    | nil =>
      obtain ⟨P, hp, e⟩ := active
      exact ⟨P, hp, e, by simp⟩
    | cons a l ih =>
      obtain ⟨P, hp, e, ok⟩ := ih
      by_cases eq : Same R x a
      · exact ⟨P, hp, e, fun y hy f => by
          rcases List.mem_cons.mp hy with rfl | k
          · exact eq
          · exact ok y k f⟩
      unfold Same at eq
      obtain ⟨Q, q⟩ := Classical.not_forall.mp eq
      have hq := Classical.byContradiction (fun t : ¬ R Q => q (fun p => False.elim (t p)))
      have bad : ¬ (Q x ↔ Q a) := fun i => q (fun _ => i)
      by_cases yes : Q x
      · refine ⟨_, intersect h P Q hp hq, ⟨e,yes⟩, fun y hy f => ?_⟩
        rcases List.mem_cons.mp hy with rfl | k
        · exact False.elim (bad ⟨fun _ => f.2, fun _ => yes⟩)
        · exact ok _ k f.1
      · refine ⟨_, h.diff _ _ hp hq, ⟨e,yes⟩, fun y hy f => ?_⟩
        rcases List.mem_cons.mp hy with rfl | k
        · exact False.elim (bad ⟨fun t => False.elim (yes t), fun t => False.elim (f.2 t)⟩)
        · exact ok _ k f.1
  obtain ⟨P, hp, e, ok⟩ := shrink all
  have iden : P = Same R x := by
    funext y
    exact propext ⟨ok y (covers y), fun f => (f P hp).mp e⟩
  rwa [← iden]

theorem membership (all : List A) (covers : ∀ x, x ∈ all) (P : A → Prop) :
    R P ↔ (∀ x, P x → ∃ Q, R Q ∧ Q x) ∧
      ∀ x y, Same R x y → P x → P y := by
  classical
  refine ⟨fun r => ⟨fun _ e => ⟨P,r,e⟩, fun _ _ s => (s _ r).mp⟩, ?_⟩
  rintro ⟨within, closed⟩
  have build (l : List A) : ∃ Q, R Q ∧ (∀ x, Q x → P x) ∧ ∀ x ∈ l, P x → Q x := by
    induction l with
    | nil => exact ⟨_, h.empty, fun _ e => False.elim e, by simp⟩
    | cons a l ih =>
      obtain ⟨Q,q,sub,ok⟩ := ih
      by_cases yes : P a
      · refine ⟨_, h.union _ _ q (atom h all covers a (within a yes)), ?_, ?_⟩
        · exact fun x e => e.elim (sub x) (fun z => closed a x z yes)
        · intro x hx e
          rcases List.mem_cons.mp hx with rfl | k
          · exact .inr (fun _ _ => Iff.rfl)
          · exact .inl (ok x k e)
      · refine ⟨Q,q,sub,fun x hx e => ?_⟩
        rcases List.mem_cons.mp hx with rfl | k
        · exact False.elim (yes e)
        · exact ok x k e
  obtain ⟨Q,q,sub,ok⟩ := build all
  have eq : Q = P := funext (fun x => propext ⟨sub x,ok x (covers x)⟩)
  rwa [← eq]

end MathematicalInvention.AllocationRing
