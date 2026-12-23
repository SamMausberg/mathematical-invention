import Std

/-!
# Prescribed-bit readers and probes along adaptive paths
228.1 Prescribed symbols
https://github.com/SamMausberg/mathematical-invention/blob/main/tex/demand/alternatives/compatible-leaves.tex#L22 · switching:correction · PrescribedReaders.correction
-/
namespace MathematicalInvention.PrescribedReaders

variable {W I : Type}

def hit (f y : Bool) : Nat := if f = y then 1 else 0

theorem success (words : List W) (h f : W → Bool) (r : Bool → W → Bool)
    (correct : ∀ x, r (h x) x = f x)
    (mass : (words.map (fun x => hit (r false x) (f x) + hit (r true x) (f x))).sum =
      words.length) :
    ∀ x ∈ words, r false x = (h x ^^ f x) := by
  let a := fun x => hit (r false x) (f x) + hit (r true x) (f x)
  have lower (x : W) : 1 ≤ a x := by
    have hx := correct x
    dsimp [a, hit]
    cases e : h x <;> rw [e] at hx <;> simp [hx]
  have all (l : List W) : l.length ≤ (l.map a).sum := by
    induction l with
    | nil => simp
    | cons x l ih =>
      have hx := lower x
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      omega
  change (words.map a).sum = words.length at mass
  induction words with
  | nil => simp
  | cons x l ih =>
    have hx := lower x
    have hl := all l
    simp only [List.length_cons, List.map_cons, List.sum_cons] at mass
    have eq : a x = 1 := by omega
    intro z hz
    rcases List.mem_cons.mp hz with hzx | hzl
    · subst z
      have hc := correct x
      dsimp [a, hit] at eq
      cases e : h x <;> rw [e] at hc <;> cases ef : f x <;>
        rw [ef] at hc eq <;> cases er : r false x <;> simp_all
    · exact ih (by omega) z hzl

theorem correction (h H : W → Bool) (r : Bool → W → Bool)
    (correct : ∀ x, r (h x) x = H x)
    (free : ∀ x, ∃ y, H x ≠ H y ∧ ∀ b, r b x = r b y) :
    ∀ x, r false x = (h x ^^ H x) := by
  intro x
  obtain ⟨y, hne, fix⟩ := free x
  have hy := correct y
  rw [← fix] at hy
  have hx := correct x
  cases ex : h x <;> cases ey : h y <;> cases ef : H x <;> cases eg : H y <;> simp_all

theorem coverage (g P : W → Bool) (flip : W → I → W) (A D : W → I → Prop)
    (toggle : ∀ x i, P (flip x i) ≠ P x)
    (first : ∀ x i, ¬A x i → g (flip x i) = g x)
    (second : ∀ x i, ¬D x i → (g (flip x i) ^^ P (flip x i)) = (g x ^^ P x)) :
    ∀ x i, A x i ∨ D x i := by
  intro x i
  by_cases ha : A x i
  · exact Or.inl ha
  right
  apply Classical.byContradiction
  intro hd
  have eq := second x i hd
  rw [first x i ha] at eq
  cases hg : g x <;> simp [hg] at eq <;> exact toggle x i eq

end MathematicalInvention.PrescribedReaders
