import Std

/-!
# Four hidden charge differences

A common legal completion forbids differences of absolute value
one, three and four. The last three switches vary over triples
with charges from minus five through zero.
110.2 Five states
https://github.com/SamMausberg/mathematical-invention/blob/main/tex/circuits/erasures/cyclic-charges.tex#L34 · charges:five · ChargeShifts.forced
-/

namespace MathematicalInvention.ChargeShifts

def safe (z : Int) := z ≠ 1 ∧ z ≠ 3 ∧ z ≠ 4 ∧ z ≠ -1 ∧ z ≠ -3 ∧ z ≠ -4

private theorem pair (x y : Int) (hx : 1 ≤ x ∧ x ≤ 5) (hy : 1 ≤ y ∧ y ≤ 5)
    (sx : safe x) (sy : safe y) (sum : safe (x+y)) (sub : safe (x-y)) :
    x = 5 ∧ y = 5 := by
  unfold safe at *
  omega

theorem forced (d a b c : Int) (small : -16 ≤ d ∧ d ≤ 16)
    (ha : 1 ≤ a ∧ a ≤ 5) (hb : 1 ≤ b ∧ b ≤ 5) (hc : 1 ≤ c ∧ c ≤ 5)
    (avoid : ∀ i j k l : Int, -1 ≤ i ∧ i ≤ 1 → -1 ≤ j ∧ j ≤ 1 →
      -1 ≤ k ∧ k ≤ 1 → -1 ≤ l ∧ l ≤ 1 → safe (i*d+j*a+k*b+l*c)) :
    a = 5 ∧ b = 5 ∧ c = 5 ∧ d % 5 = 0 := by
  have x : safe a := by simpa using avoid 0 1 0 0 (by decide) (by decide) (by decide) (by decide)
  have y : safe b := by simpa using avoid 0 0 1 0 (by decide) (by decide) (by decide) (by decide)
  have z : safe c := by simpa using avoid 0 0 0 1 (by decide) (by decide) (by decide) (by decide)
  obtain ⟨rfl, rfl⟩ := pair a b ha hb x y
    (by simpa using avoid 0 1 1 0 (by decide) (by decide) (by decide) (by decide))
    (by simpa [Int.sub_eq_add_neg] using avoid 0 1 (-1) 0 (by decide) (by decide) (by decide) (by decide))
  have last := (pair 5 c ha hc x z
    (by simpa using avoid 0 1 0 1 (by decide) (by decide) (by decide) (by decide))
    (by simpa [Int.sub_eq_add_neg] using avoid 0 1 0 (-1) (by decide) (by decide) (by decide) (by decide))).2
  subst c
  refine ⟨rfl, rfl, rfl, ?_⟩
  have h := avoid 1 0 0 0 (by decide) (by decide) (by decide) (by decide)
  have p := avoid 1 1 0 0 (by decide) (by decide) (by decide) (by decide)
  have q := avoid 1 1 1 0 (by decide) (by decide) (by decide) (by decide)
  have r := avoid 1 1 1 1 (by decide) (by decide) (by decide) (by decide)
  have u := avoid 1 (-1) 0 0 (by decide) (by decide) (by decide) (by decide)
  have v := avoid 1 (-1) (-1) 0 (by decide) (by decide) (by decide) (by decide)
  have w := avoid 1 (-1) (-1) (-1) (by decide) (by decide) (by decide) (by decide)
  unfold safe at h p q r u v w
  omega

end MathematicalInvention.ChargeShifts
