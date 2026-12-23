import Std

/-!
# Disjoint compatible leaves under a common mass bound
228.2 Packing compatible leaves
https://github.com/SamMausberg/mathematical-invention/blob/main/tex/demand/alternatives/compatible-leaves.tex#L59 · switching:pack · LeafPacking.packing
-/
namespace MathematicalInvention.LeafPacking

variable {α β : Type}

def total (l : List α) (f : α → Nat) := (l.map f).sum

theorem mono (l : List α) {f g : α → Nat} (h : ∀ a ∈ l, f a ≤ g a) :
    total l f ≤ total l g := by
  induction l with
  | nil => simp [total]
  | cons a l ih =>
    have ht := ih (by simp_all)
    have ha := h a (by simp)
    simp [total] at *
    omega

theorem zero_sum (l : List α) : (l.map (fun _ => (0 : Nat))).sum = 0 := by
  induction l <;> simp_all

theorem swap (l : List α) (r : List β) (f : α → β → Nat) :
    total l (fun a => total r (f a)) = total r (fun b => total l (fun a => f a b)) := by
  induction l with
  | nil => simp [total, zero_sum]
  | cons a l ih =>
    have add (g h : β → Nat) :
        total r (fun b => g b + h b) = total r g + total r h := by
      clear ih
      induction r with
      | nil => simp [total]
      | cons b r hr => simp [total] at *; omega
    change total r (f a) + total l (fun i => total r (f i)) = _
    rw [ih, ← add]
    simp [total]

theorem single (l : List α) (f : α → Nat) (m : Nat)
    (unique : l.Pairwise (fun a b => f a = 0 ∨ f b = 0))
    (cap : ∀ a ∈ l, f a ≤ m) : total l f ≤ m := by
  induction l with
  | nil => simp [total]
  | cons a l ih =>
    obtain ⟨ha, ht⟩ := List.pairwise_cons.mp unique
    have hh := cap a (by simp)
    by_cases hz : f a = 0
    · have h := ih ht (fun b hb => cap b (by simp [hb]))
      simpa [total, hz] using h
    · have z := mono (g := fun _ => 0) l (f := f)
        (fun b hb => by simp [(ha b hb).resolve_left hz])
      simp [total, zero_sum] at z ⊢
      omega

/-- Integer masses in a common denominator. Each row represents a first
leaf and each column one possible second leaf. -/
theorem packing (l : List α) (r : List β) (mass : β → Nat)
    (edge : α → β → Nat) (B : Nat)
    (pos : 0 < total r mass)
    (lower : ∀ a ∈ l, total r mass ≤ B * total r (edge a))
    (cap : ∀ a ∈ l, ∀ b ∈ r, edge a b ≤ mass b)
    (sep : ∀ b ∈ r, l.Pairwise (fun a c => edge a b = 0 ∨ edge c b = 0)) :
    l.length ≤ B := by
  have upper : total l (fun a => total r (edge a)) ≤ total r mass := by
    rw [swap]
    exact mono r (fun b hb => single _ _ _ (sep b hb) (fun a ha => cap a ha b hb))
  have low : l.length * total r mass ≤ B * total l (fun a => total r (edge a)) := by
    clear upper sep cap
    induction l with
    | nil => simp [total]
    | cons a l ih =>
      have h := ih (fun b hb => lower b (by simp [hb]))
      have ha := lower a (by simp)
      simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
      change _ ≤ B * (total r (edge a) + total l _)
      rw [Nat.mul_add]
      omega
  exact Nat.le_of_mul_le_mul_right (Nat.le_trans low (Nat.mul_le_mul_left _ upper)) pos


theorem count (l : List α) (d : Nat) : total l (fun _ => d) = l.length * d := by
  induction l with
  | nil => simp [total]
  | cons a l ih =>
    simp [total, Nat.add_mul] at ih ⊢
    omega

/-- Rows are labels and columns are symbols. Use one incidence per
witnessing symbol, even if there are many compatible first leaves. -/
theorem paired (labels : List α) (symbols : List β) (inc : α → β → Nat)
    (B τ : Nat) (hits : τ ≤ labels.length)
    (two : ∀ a ∈ labels, 2 ≤ total symbols (inc a))
    (pack : ∀ b ∈ symbols, total labels (fun a => inc a b) ≤ B) :
    2*τ ≤ symbols.length * B := by
  have h := mono labels (f := fun _ => 2) two
  rw [count, swap] at h
  have k := mono symbols (g := fun _ => B) pack
  rw [count] at k
  omega

end MathematicalInvention.LeafPacking
