import Std

/-! # 13.1 Coordinate shifts

https://github.com/SamMausberg/mathematical-invention/blob/main/tex/information/observations/translated-queries.tex#L3 · reuse:coordinates · Translations.recover
Boolean xor and conjunction give addition and multiplication over the binary field.
-/

namespace MathematicalInvention.Translations

abbrev Bits (n : Nat) := Fin n → Bool

def dot : {n : Nat} → Bits n → Bits n → Bool
  | 0, _, _ => false
  | _ + 1, x, y => (x 0 && y 0) ^^ dot (x ∘ Fin.succ) (y ∘ Fin.succ)

variable {n : Nat}

def flip (x : Bits n) (i : Fin n) : Bits n :=
  fun j => if j = i then !(x j) else x j

theorem dot_comm (x y : Bits n) : dot x y = dot y x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [dot, dot, Bool.and_comm, ih]

theorem dot_flip (x y : Bits n) (i : Fin n) :
    dot (flip x i) y = (dot x y ^^ y i) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      have h : flip x 0 ∘ Fin.succ = x ∘ Fin.succ := by
        funext j
        simp [flip, Fin.succ_ne_zero]
      rw [dot, dot, h]
      have e : flip x 0 0 = !(x 0) := by simp [flip]
      rw [e]
      cases x 0 <;> cases y 0 <;> simp
    | succ i =>
      have h : flip x i.succ ∘ Fin.succ = flip (x ∘ Fin.succ) i := by
        funext j
        simp [flip]
      have e : flip x i.succ 0 = x 0 := by simp [flip, Ne.symm (Fin.succ_ne_zero i)]
      rw [dot, dot, e, h, ih, Bool.xor_assoc]
      rfl

def value (x y : Bits n) (w : Bool) : Bool := w ^^ dot x y

theorem first (x y : Bits n) (w : Bool) (i : Fin n) :
    value (flip x i) y w = (value x y w ^^ y i) := by
  simp only [value, dot_flip, Bool.xor_assoc]

theorem second (x y : Bits n) (w : Bool) (i : Fin n) :
    value x (flip y i) w = (value x y w ^^ x i) := by
  unfold value
  rw [dot_comm x, dot_flip, dot_comm y, Bool.xor_assoc]

/-- The unshifted value and the two families of coordinate shifts determine
the two binary vectors and the free bit. -/
theorem recover {x y x' y' : Bits n} {w w' : Bool}
    (base : value x y w = value x' y' w')
    (rows : ∀ i, value (flip x i) y w = value (flip x' i) y' w')
    (cols : ∀ i, value x (flip y i) w = value x' (flip y' i) w') :
    x = x' ∧ y = y' ∧ w = w' := by
  have hx : x = x' := by
    funext i
    simpa only [second, base, Bool.xor_right_inj] using cols i
  have hy : y = y' := by
    funext i
    simpa only [first, base, Bool.xor_right_inj] using rows i
  refine ⟨hx, hy, ?_⟩
  simpa only [value, hx, hy, Bool.xor_left_inj] using base

end MathematicalInvention.Translations
