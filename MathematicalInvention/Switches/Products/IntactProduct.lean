import Std

/-!
# Prices with unequal demand

Prices and weights are in decreasing order of demand. A singleton
comparison is needed only in the presence of a first weight drop.
174.4 Unequal demand
https://github.com/SamMausberg/mathematical-invention/blob/main/tex/switches/products/intact-product.tex#L158 · switch:demand · Demand.comparison
-/
namespace MathematicalInvention.Demand

def total (p : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => total p n + p n

def bill (p w : Nat → Nat) := total fun i => w i * p i

theorem prefixGap (p q w : Nat → Nat) (first : w 0 = w 1 ∨ p 0 ≤ q 0)
    (down : ∀ i, w (i+1) ≤ w i)
    (n : Nat) (h : ∀ i, 2 ≤ i → i ≤ n → total p i ≤ total q i) :
    bill p w n + w n * total q n ≤ bill q w n + w n * total p n := by
  induction n with
  | zero => simp [bill, total]
  | succ n ih =>
    specialize ih fun i hi le => h i hi (by omega)
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (down n)
    have adjust : d * total p (n+1) ≤ d * total q (n+1) := by
      by_cases hn : 2 ≤ n+1
      · exact Nat.mul_le_mul_left _ (h _ hn (by omega))
      · have : n = 0 := by omega
        subst n
        change w 0 = w 1 + d at hd
        rcases first with same | le
        · have : d = 0 := by omega
          simp [this]
        · apply Nat.mul_le_mul_left
          simpa [total] using le
    unfold bill at *
    rw [hd, Nat.add_mul, Nat.add_mul] at ih
    simp only [total, hd, Nat.mul_add, Nat.add_mul] at adjust ⊢
    omega

theorem comparison (p q w : Nat → Nat) (first : w 0 = w 1 ∨ p 0 ≤ q 0)
    (down : ∀ i, w (i+1) ≤ w i)
    {n : Nat} (two : 2 ≤ n) (positive : 0 < w n)
    (h : ∀ i, 2 ≤ i → i ≤ n → total p i ≤ total q i) :
    bill p w n ≤ bill q w n ∧ (bill p w n = bill q w n → total p n = total q n) := by
  have base := h n two (Nat.le_refl _)
  have aux := prefixGap p q w first down n h
  have := Nat.mul_le_mul_left (w n) base
  refine ⟨by omega, ?_⟩
  intro equal
  apply Classical.byContradiction
  intro ne
  have := Nat.mul_lt_mul_of_pos_left (show total p n < total q n by omega) positive
  omega

/-- The price change for the exceptional record, now in line order. -/
theorem surcharge (p q w : Nat → Nat) (m : Nat) (start : p 0 = 1) (free : q 0 = 0)
    (rest : ∀ i, 0 < i → q i = p i + if m ≤ i then 1 else 0)
    {n : Nat} (nonempty : 0 < n) :
    bill q w n + w 0 = bill p w n +
      total (fun i => if 0 < i ∧ m ≤ i then w i else 0) n := by
  induction n with
  | zero => omega
  | succ i ih =>
    cases i with
    | zero => simp [bill, total, start, free]
    | succ i =>
      specialize ih (by omega)
      unfold bill at *
      simp only [total] at ih ⊢
      rw [rest (i+1) (by omega)]
      by_cases h : m ≤ i+1 <;> simp [h, Nat.mul_add] <;> omega

end MathematicalInvention.Demand
