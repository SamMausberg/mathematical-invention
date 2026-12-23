import Std

/-! # 1.2 Triangular tables and 1.6 Fixed entries

https://github.com/SamMausberg/mathematical-invention/blob/main/tex/matrices/counts/interval-deletions.tex#L36 · del:tables · Readings.indices
https://github.com/SamMausberg/mathematical-invention/blob/main/tex/matrices/counts/interval-deletions.tex#L80 · del:contexts · Readings.determines_iff
Indices start at zero.
-/

namespace MathematicalInvention.Readings

variable {n : Nat} {Piece : Type} (g : Fin n → Fin n → Bool)

/-- An entry of the outer product of column i and row j. -/
def entry (i j a b : Fin n) : Bool := g a i && g j b

/-- Each pair of indices is determined by its table of binary readings. -/
theorem indices
    (diag : ∀ a, g a a = true)
    (above : ∀ a b, a < b → g a b = false)
    {i j k l : Fin n}
    (same : ∀ a b, entry g i j a b = entry g k l a b) :
    i = k ∧ j = l := by
  have hij := same i j
  have hkl := same k l
  simp only [entry, diag, Bool.true_and, Bool.and_eq_true, eq_comm (a := true)] at hij hkl
  have lower : ∀ a b, g a b = true → b ≤ a := by
    intro a b h
    by_cases hab : a < b
    · simp [above a b hab] at h
    · omega
  exact ⟨Fin.le_antisymm (lower k i hkl.1) (lower i k hij.1),
    Fin.le_antisymm (lower l j hij.2) (lower j l hkl.2)⟩

theorem distinct
    (diag : ∀ a, g a a = true)
    (above : ∀ a b, a < b → g a b = false)
    (piece : Fin n → Fin n → Piece)
    (readout : Fin n → Piece → Fin n → Bool)
    (law : ∀ i j a b, readout a (piece i j) b = entry g i j a b)
    {i j k l : Fin n} (h : piece i j = piece k l) :
    i = k ∧ j = l := by
  apply indices g diag above
  intro a b
  rw [← law, ← law, h]

/-- Agreement on S must determine the indices for every admissible table. -/
def Determines (S : Fin n → Fin n → Prop) : Prop :=
  ∀ G : Fin n → Fin n → Bool, (∀ a, G a a = true) →
    (∀ a b, a < b → G a b = false) →
    ∀ i j k l, (∀ a b, S a b → entry G i j a b = entry G k l a b) →
      i = k ∧ j = l

private def shear (r c x y : Fin n) := decide (x = y ∨ x = r ∧ y = c)

private theorem shear_above {r c : Fin n} (h : c < r) (x y : Fin n) (hxy : x < y) :
    shear r c x y = false := by
  simp [shear]
  omega

/-- For n ≥ 3 precisely the bottom left entry is dispensable. -/
theorem determines_iff (hn : 3 ≤ n) (S : Fin n → Fin n → Prop) :
    Determines S ↔ ∀ a b, a.val + 1 < n ∨ 0 < b.val → S a b := by
  constructor
  · intro det a b hab
    apply Classical.byContradiction
    intro omitCell
    have away : ∀ x y, S x y → x ≠ a ∨ y ≠ b := by
      intro x y h
      grind
    have choice : (∃ k, a < k ∧ k ≠ b) ∨ (∃ l, l < b ∧ l ≠ a) := by
      have alt : (∃ k : Nat, a.val < k ∧ k < n ∧ k ≠ b.val) ∨
          (∃ l : Nat, l < b.val ∧ l ≠ a.val) := by
        by_cases h : a.val + 1 < n ∧ a.val + 1 ≠ b.val
        · exact Or.inl ⟨a.val + 1, by omega⟩
        by_cases h' : a.val + 2 < n
        · exact Or.inl ⟨a.val + 2, by omega⟩
        by_cases ha : a.val = 0
        · exact Or.inr ⟨1, by omega⟩
        · exact Or.inr ⟨0, by omega⟩
      rcases alt with ⟨k, hk, hn', hne⟩ | ⟨l, hl, hne⟩
      · exact Or.inl ⟨⟨k, hn'⟩, hk, fun e => hne (congrArg Fin.val e)⟩
      · exact Or.inr ⟨⟨l, by omega⟩, hl, fun e => hne (congrArg Fin.val e)⟩
    rcases choice with ⟨k, hk, hkb⟩ | ⟨l, hl, hla⟩
    · have eq := det (shear k a) (by simp [shear]) (shear_above hk) a b k b (by
        intro x y h
        have := away x y h
        rw [Bool.eq_iff_iff]
        simp only [entry, shear, Bool.and_eq_true, decide_eq_true_eq]
        grind)
      omega
    · have eq := det (shear b l) (by simp [shear]) (shear_above hl) a b a l (by
        intro x y h
        have := away x y h
        rw [Bool.eq_iff_iff]
        simp only [entry, shear, Bool.and_eq_true, decide_eq_true_eq]
        grind)
      omega
  · intro cover G diag above i j k l same
    have bound : ∀ i j k l : Fin n,
        (∀ a b, S a b → entry G i j a b = entry G k l a b) → k ≤ i ∧ j ≤ l := by
      intro i j k l h
      by_cases h₁ : i < k
      · have := h i j (cover i j (by omega))
        simp [entry, diag, above i k h₁] at this
      by_cases h₂ : l < j
      · have := h i j (cover i j (by omega))
        simp [entry, diag, above l j h₂] at this
      omega
    have := bound i j k l same
    have := bound k l i j (fun a b h => (same a b h).symm)
    omega

end MathematicalInvention.Readings
