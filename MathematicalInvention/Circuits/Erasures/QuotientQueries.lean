import Std

/-!
# Distinguishing two maximal separating kernels

Count vectors are signed. An ambient additive subgroup imposes
the mass constraint. A witness in the sum of the kernels gives
one vector naming distinct colors in the two quotients.
109.4 Distinguishing kernels
https://github.com/SamMausberg/mathematical-invention/blob/main/tex/circuits/erasures/off-promise-answers.tex#L97 · rules:distinguish · QuotientQueries.distinguish
-/

namespace MathematicalInvention.QuotientQueries

abbrev Vec (C : Type) := C → Int

variable {C : Type}

def sub (x y : Vec C) : Vec C := fun j => x j - y j
def plus (x y : Vec C) : Vec C := fun j => x j + y j

structure Subgroup (C : Type) where
  mem : Vec C → Prop
  zero : mem (fun _ => 0)
  diff : ∀ {x y}, mem x → mem y → mem (sub x y)

def join (H K : Subgroup C) : Subgroup C where
  mem z := ∃ u v, H.mem u ∧ K.mem v ∧ z = plus u v
  zero := ⟨_, _, H.zero, K.zero, by funext j; rfl⟩
  diff := by
    rintro _ _ ⟨u, v, hu, kv, rfl⟩ ⟨u', v', hu', kv', rfl⟩
    refine ⟨_, _, H.diff hu hu', K.diff kv kv', ?_⟩
    funext j
    simp only [sub, plus]
    omega

def separates (name : C → Vec C) (H : Subgroup C) :=
  ∀ i j, H.mem (sub (name i) (name j)) → i = j

theorem distinguish (name : C → Vec C) (L H K : Subgroup C)
    (names : ∀ i, L.mem (name i))
    (inside : ∀ v, H.mem v → L.mem v)
    (other : ∀ v, K.mem v → L.mem v)
    (maximal : ∀ J : Subgroup C, (∀ v, J.mem v → L.mem v) → (∀ v, H.mem v → J.mem v) →
      separates name J → ∀ v, J.mem v → H.mem v)
    (strict : ∃ v, K.mem v ∧ ¬ H.mem v) :
    ∃ i j z, i ≠ j ∧ L.mem z ∧ H.mem (sub (name i) z) ∧ K.mem (sub z (name j)) := by
  have amb : ∀ z, (join H K).mem z → L.mem z := by
    rintro _ ⟨u, v, hu, kv, rfl⟩
    have eq : plus u v = sub u (sub (fun _ => 0) v) := by
      funext j
      simp [plus, sub]
    rw [eq]
    exact L.diff (inside _ hu) (L.diff L.zero (other _ kv))
  have left : ∀ z, H.mem z → (join H K).mem z := by
    intro z hz
    exact ⟨_, _, hz, K.zero, by funext j; simp [plus]⟩
  have bad : ¬separates name (join H K) := by
    intro sep
    obtain ⟨v, hv, neg⟩ := strict
    exact neg (maximal _ amb left sep v ⟨_, _, H.zero, hv, by funext j; simp [plus]⟩)
  apply Classical.byContradiction
  intro none
  apply bad
  intro i j h
  obtain ⟨u, v, hu, kv, eq⟩ := h
  have l := L.diff (names i) (inside _ hu)
  have e₁ : sub (name i) (sub (name i) u) = u := by
    funext a
    simp only [sub]
    omega
  have e₂ : sub (sub (name i) u) (name j) = v := by
    funext a
    have e := congrFun eq a
    simp only [sub, plus] at e ⊢
    omega
  exact Classical.byContradiction fun ne => none ⟨i, j, _, ne, l, by rwa [e₁], by rwa [e₂]⟩

end MathematicalInvention.QuotientQueries
