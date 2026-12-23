import Std

/-!
# Cancellation on intersections of leaf cylinders
229.1 A second witness
https://github.com/SamMausberg/mathematical-invention/blob/main/tex/demand/alternatives/meeting-sets.tex#L14 · meeting:partner · PartnerLeaf.companion
-/
namespace MathematicalInvention.PartnerLeaf

variable {α β γ : Type}

def mass (l : List α) (f : α → Int) := (l.map f).sum

theorem vanish (l : List α) (f : α → Int) (h : ∀ a ∈ l, f a = 0) :
    mass l f = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change f a + mass l f = 0
    rw [h a (by simp), ih (fun b hb => h b (by simp [hb])), Int.zero_add]

/-- Permuting an intersection by flipping an unqueried coordinate cancels its sign. -/
theorem flip (l : List α) (f : α → Int) (toggle : α → α)
    (perm : (l.map toggle).Perm l) (neg : ∀ a, f (toggle a) = -f a) : mass l f = 0 := by
  have same {x y : List Int} (h : x.Perm y) : x.sum = y.sum := by
    induction h with
    | nil => rfl
    | cons _ _ ih => simp [ih]
    | swap => simp only [List.sum_cons]; omega
    | trans _ _ h₁ h₂ => exact Eq.trans h₁ h₂
  have hp := same (perm.map f)
  have eq : mass (l.map toggle) f = -mass l f := by
    clear perm hp
    induction l with
    | nil => simp [mass]
    | cons a l ih => simp [mass, neg] at ih ⊢; omega
  unfold mass at *
  omega

theorem interchange (l : List α) (r : List β) (f : α → β → Int) :
    mass l (fun a => mass r (f a)) = mass r (fun b => mass l (fun a => f a b)) := by
  induction l with
  | nil =>
    symm
    exact vanish _ _ (fun _ _ => rfl)
  | cons a l ih =>
    have add (g h : β → Int) :
        mass r (fun b => g b + h b) = mass r g + mass r h := by
      clear ih
      induction r with
      | nil => simp [mass]
      | cons b r hr => simp [mass] at *; omega
    change mass r (f a) + mass l (fun i => mass r (f i)) = _
    rw [ih, ← add]
    simp [mass]

/-- The designated symbol is separated from the remaining symbols. A piece
is the signed total on a second leaf restricted to the first cylinder. -/
theorem companion (words : List α) (others : List β) (leaves : β → List γ)
    (v : α → Int) (sign : α → β → Int) (piece : β → γ → Int)
    (cover : β → γ → Prop)
    (balance : ∀ a ∈ words, v a + mass others (sign a) = 0)
    (witness : mass words v ≠ 0)
    (decompose : ∀ b ∈ others, mass words (fun a => sign a b) = mass (leaves b) (piece b))
    (cancel : ∀ b ∈ others, ∀ c ∈ leaves b, ¬cover b c → piece b c = 0) :
    ∃ b ∈ others, ∃ c ∈ leaves b, cover b c := by
  classical
  apply Classical.byContradiction
  intro bad
  have h : mass words (fun a => mass others (sign a)) = 0 := by
    rw [interchange]
    apply vanish
    intro b hb
    rw [decompose b hb]
    exact vanish _ _ (fun c hc => cancel b hb c hc (fun e => bad ⟨b,hb,c,hc,e⟩))
  apply witness
  have ht : mass words v + mass words (fun a => mass others (sign a)) = 0 := by
    clear witness h decompose
    induction words with
    | nil => simp [mass]
    | cons a l ih =>
      have hh := balance a (by simp)
      have hr := ih (fun b hb => balance b (by simp [hb]))
      simp only [mass, List.map_cons, List.sum_cons] at *
      omega
  omega

theorem separation (R b s p common : Nat) (space : 14*b ≤ R) (cheap : s < b)
    (budget : p ≤ R + 4*b + s)
    (both : 2 * (R - (2*b + 2*s)) ≤ p + common) : s < common := by omega

end MathematicalInvention.PartnerLeaf
