import Std

/-!
# Paired demand with an arbitrary middle price
198.1 All minimizing rows
https://github.com/SamMausberg/mathematical-invention/blob/main/tex/switches/bypasses/paired-demand.tex#L9 · switch:paired · Paired.lower
-/
namespace MathematicalInvention.Paired

structure Row where
  p : Nat
  l : Nat
  r : Nat
  pos : 0 < p

def mass (xs : List Row) := (xs.map Row.p).sum
def bill (xs : List Row) := (xs.map fun x => x.p * (x.l+x.r)).sum

theorem weighted (xs : List Row) (d : Nat) (h : ∀ x ∈ xs, d ≤ x.l + x.r) :
    mass xs * d ≤ bill xs ∧
    (bill xs = mass xs * d → ∀ x ∈ xs, x.l + x.r = d) := by
  induction xs with
  | nil => simp [mass, bill]
  | cons a l ih =>
    obtain ⟨b,e⟩ := ih (fun x hx => h x (by simp [hx]))
    have u := h a (by simp)
    have v := Nat.mul_le_mul_left a.p u
    have m : mass (a::l) = a.p + mass l := by simp [mass]
    have c : bill (a::l) = a.p * (a.l + a.r) + bill l := by simp [bill]
    rw [m,c,Nat.add_mul]
    refine ⟨by omega, ?_⟩
    intro he x hx
    rcases List.mem_cons.mp hx with rfl | hl
    · exact Nat.eq_of_mul_eq_mul_left x.pos (by omega)
    · exact e (by omega) x hl

theorem lower (xs : List Row) (D s w : Nat)
    (pair : ∀ x ∈ xs, D ≤ x.l+x.r)
    (triple : ∀ x ∈ xs, 2*D ≤ x.l+x.r+s) :
    min ((mass xs+w)*D) (mass xs*(2*D)) ≤ bill xs + w*s := by
  let p := mass xs
  have a : p*D ≤ bill xs := (weighted xs D pair).1
  have b : p*(2*D-s) ≤ bill xs :=
    (weighted xs (2*D-s) (fun x hx => by have := triple x hx; omega)).1
  have c : p*(2*D) ≤ bill xs + p*s := calc
    _ ≤ p*((2*D-s)+s) := Nat.mul_le_mul_left _ (by omega)
    _ ≤ _ := by rw [Nat.mul_add]; omega
  change min ((p+w)*D) (p*(2*D)) ≤ _
  rw [Nat.add_mul]
  by_cases hs : D ≤ s
  · have := Nat.mul_le_mul_left w hs
    omega
  rcases Nat.le_total p w with h|h
  · have := Nat.mul_le_mul_right s h
    omega
  · have e := Nat.mul_le_mul_right (D-s) h
    rw [Nat.mul_sub,Nat.mul_sub] at e
    have y := Nat.mul_le_mul_left p (show s ≤ D by omega)
    rw [show p*(2*D) = p*D+p*D by grind] at c
    omega

end MathematicalInvention.Paired
