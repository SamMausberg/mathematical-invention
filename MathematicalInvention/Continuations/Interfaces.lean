import Std

/-!
# Two interfaces on a common space

The inclusion arguments require only the displayed cancellation laws
and the zero and subtraction conditions, without a scalar action.
148.2 Composition of boundary spaces
https://github.com/SamMausberg/mathematical-invention/blob/main/tex/continuations/spanning-interfaces.tex#L47 · span:compose · Interfaces.composition
-/
namespace MathematicalInvention.Interfaces

variable {V : Type}
abbrev Space (V : Type) := V → Prop
def plus (add : V → V → V) (p q : Space V) : Space V :=
  fun v => ∃ x y, p x ∧ q y ∧ add x y = v

def cap (p q : Space V) : Space V := fun v => p v ∧ q v

theorem composition (add : V → V → V) (neg : V → V) (zero : V)
    (left : ∀ x y, add (neg y) (add x y) = x)
    (right : ∀ x y, add (neg x) (add x y) = y)
    (rz : ∀ x, add x zero = x)
    (P Q R S T : Space V) (r0 : R zero)
    (sp : ∀ x, S x → P x) (tq : ∀ x, T x → Q x)
    (qn : ∀ y, Q y → Q (neg y))
    (pn : ∀ y, P y → P (neg y)) :
    let H := cap S (plus add Q R)
    let K := cap T (plus add P R)
    cap (plus add S T) R = cap (plus add H K) R ∧ cap S T = cap H K := by
  constructor
  · funext v
    apply propext
    constructor
    · rintro ⟨⟨x, y, sx, ty, rfl⟩, r⟩
      have hx : plus add Q R (add (neg y) (add x y)) := ⟨_,_,qn _ (tq y ty),r,rfl⟩
      have hy : plus add P R (add (neg x) (add x y)) := ⟨_,_,pn _ (sp x sx),r,rfl⟩
      rw [left] at hx
      rw [right] at hy
      exact ⟨⟨x, y, ⟨sx,hx⟩, ⟨ty,hy⟩, rfl⟩, r⟩
    · rintro ⟨⟨x, y, hx, hy, rfl⟩, r⟩
      exact ⟨⟨x, y, hx.1, hy.1, rfl⟩, r⟩
  · funext v
    exact propext ⟨fun h =>
      ⟨⟨h.1,v,zero,tq v h.2,r0,rz v⟩,⟨h.2,v,zero,sp v h.1,r0,rz v⟩⟩,
      fun h => ⟨h.1.1,h.2.1⟩⟩

end MathematicalInvention.Interfaces
