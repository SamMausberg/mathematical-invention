import Std

/-!
# Edge assignments with common margins

The edge alphabet has size M. There are d free coordinates after
s margins are fixed, with at most 4M choices at each margin.
81.3 Common margins
https://github.com/SamMausberg/mathematical-invention/blob/main/tex/routing/histories/square-torus.tex#L141 · gridinfo:margins · CommonMargins.many
-/

namespace MathematicalInvention.CommonMargins

variable {A B : Type}

private theorem split (p : A → Bool) (xs : List A) :
    (xs.filter p).length + (xs.filter (fun x => !(p x))).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons a t ih =>
    cases h : p a <;> simp [List.filter, h] <;> omega

/-- Retain a sublist on which all the reported data agree. -/
theorem fibre (f : A → B) (ys : List B) (xs : List A)
    (covers : ∀ x ∈ xs, f x ∈ ys) :
    ∃ zs : List A, zs.Sublist xs ∧ (∀ x ∈ zs, ∀ y ∈ zs, f x = f y) ∧
      xs.length ≤ ys.length * zs.length := by
  classical
  induction ys generalizing xs with
  | nil =>
    cases xs with
    | nil => exact ⟨[], List.Sublist.refl _, by simp, by simp⟩
    | cons a l => exact False.elim (by simpa using covers a (by simp))
  | cons b t ih =>
    let p := fun x => decide (f x = b)
    let left := xs.filter p
    let right := xs.filter (fun x => !(p x))
    have h : ∀ x ∈ right, f x ∈ t := by
      intro x hx
      have r := List.mem_filter.mp hx
      have d : f x ≠ b := by simpa [p] using r.2
      exact (List.mem_cons.mp (covers x r.1)).resolve_left d
    obtain ⟨zs,sub,eq,bound⟩ := ih right h
    have lengths : left.length + right.length = xs.length := split p xs
    rw [List.length_cons]
    by_cases hl : left.length ≤ zs.length
    · refine ⟨zs, sub.trans List.filter_sublist, eq, ?_⟩
      rw [Nat.succ_mul]
      omega
    · refine ⟨left,List.filter_sublist,?_,?_⟩
      · have same (x) (hx : x ∈ left) : f x = b := by
          simpa [p] using (List.mem_filter.mp hx).2
        exact fun x hx y hy => (same x hx).trans (same y hy).symm
      · have := Nat.mul_le_mul_left t.length (show zs.length ≤ left.length by omega)
        rw [Nat.succ_mul]
        omega

/-- The selected assignments have distinct chord coordinates whenever
the chord coordinates and the margins together distinguish assignments. -/
theorem many {C : Type} (margins : A → B) (chords : A → C)
    (xs : List A) (ys : List B) (M s d : Nat)
    (positive : 0 < M) (distinct : xs.Nodup)
    (inputs : xs.length = M^(d+s)) (outputs : ys.length ≤ (4*M)^s)
    (covers : ∀ x ∈ xs, margins x ∈ ys)
    (unique : ∀ x ∈ xs, ∀ y ∈ xs, margins x = margins y → chords x = chords y → x = y) :
    ∃ zs : List A, zs.Sublist xs ∧ zs.Nodup ∧
      (∀ x ∈ zs, ∀ y ∈ zs, margins x = margins y) ∧
      (∀ x ∈ zs, ∀ y ∈ zs, chords x = chords y → x = y) ∧
      M^d ≤ 4^s * zs.length := by
  obtain ⟨zs,sub,eq,bound⟩ := fibre margins ys xs covers
  refine ⟨zs, sub, distinct.sublist sub, eq, ?_, ?_⟩
  · exact fun x hx y hy => unique x (sub.subset hx) y (sub.subset hy) (eq x hx y hy)
  · have h := Nat.le_trans bound (Nat.mul_le_mul_right zs.length outputs)
    rw [inputs, Nat.pow_add, Nat.mul_pow, Nat.mul_assoc, Nat.mul_comm (M^s),
      ← Nat.mul_assoc] at h
    exact Nat.le_of_mul_le_mul_right h (Nat.pow_pos positive)

end MathematicalInvention.CommonMargins
