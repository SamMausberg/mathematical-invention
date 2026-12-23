import Std

/-!
# A single child for all normalized costs

The common denominator is cleared. Load is a sum of normalized costs,
and size is the length of a child.
209.1 Simultaneous extraction
https://github.com/SamMausberg/mathematical-invention/blob/main/tex/reading/exponents/chain-compression.tex#L22 · price:extract · Selection.simultaneous
-/
namespace MathematicalInvention.Selection

theorem select {X : Type} (w s : X → Nat) (l : List X) (ne : l ≠ []) :
    ∃ x ∈ l, w x * (l.map s).sum ≤ (l.map w).sum * s x := by
  let L := (l.map s).sum
  let A := (l.map w).sum
  have exceed (u : List X) (bad : ∀ x ∈ u, A*s x < w x*L) :
      A*(u.map s).sum + u.length ≤ (u.map w).sum*L := by
    induction u with
    | nil => simp
    | cons a u ih =>
      have k := bad a (by simp)
      have e := ih (fun x hx => bad x (by simp [hx]))
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_add, Nat.add_mul]
      omega
  apply Classical.byContradiction
  intro h
  have t := exceed l (fun x hx => Nat.lt_of_not_ge (fun hy => h ⟨x,hx,hy⟩))
  change A*L + l.length ≤ A*L at t
  exact ne (List.length_eq_zero_iff.mp (by omega))

theorem simultaneous {X : Type} (load size : X → Nat) (xs : List X)
    (ne : xs ≠ []) (pos : ∀ x ∈ xs, 0 < size x) :
    ∃ x ∈ xs, ∃ k : Nat, 1 ≤ k ∧
      k * size x ≤ (xs.map size).sum ∧
      (xs.map size).sum ≤ 2*(k * size x) ∧
      ∀ cost denom : Nat, cost * denom ≤ load x →
        k * cost * denom ≤ (xs.map load).sum := by
  obtain ⟨x,hx,h⟩ := select load size xs ne
  have hpos := pos x hx
  let L := (xs.map size).sum
  let k := L / size x
  have one (u : List X) (hu : x ∈ u) : size x ≤ (u.map size).sum := by
    induction u with
    | nil => simp at hu
    | cons a u ih =>
      simp only [List.map_cons, List.sum_cons]
      rcases List.mem_cons.mp hu with rfl | hu
      · omega
      · have := ih hu
        omega
  have sm : size x ≤ L := one xs hx
  have ge : 1 ≤ k := (Nat.le_div_iff_mul_le hpos).mpr (by simpa)
  have le : k * size x ≤ L := Nat.div_mul_le_self _ _
  have gt : L < (k+1)*size x := by rw [Nat.mul_comm]; exact Nat.lt_mul_div_succ L hpos
  have m : size x ≤ k * size x := Nat.le_mul_of_pos_left _ ge
  refine ⟨x,hx,k,ge,le,?_,?_⟩
  · rw [Nat.add_mul, Nat.one_mul] at gt
    change L ≤ _
    omega
  · intro c d e
    apply Nat.le_of_mul_le_mul_right _ hpos
    calc
      _ = (c*d)*(k*size x) := by grind
      _ ≤ load x * L := Nat.mul_le_mul e le
      _ ≤ _ := h

end MathematicalInvention.Selection
