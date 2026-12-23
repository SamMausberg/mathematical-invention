import Std

/-!
# Conditional obstructions to simultaneous avoidance
220.1 Two conditional lower bounds
https://github.com/SamMausberg/mathematical-invention/blob/main/tex/demand/avoidance/conditional-locations.tex#L3 · seven:lower · HardClasses.joint
-/
namespace MathematicalInvention.HardClasses

structure Witness (n S X cap : Nat) where
  high : Nat
  own : Nat
  four : Nat
  total : S ≤ 4*n + high
  fits : high ≤ n
  charge : X ≤ 3*(n-high) + four + 5*own
  reserve : 0 < own → four + own ≤ cap
  lists : own = 0 → four ≤ 5*cap

theorem side {n S X cap : Nat} (w : Witness n S X cap) :
    X + 3*S ≤ 15*n + 5*cap := by
  have := w.total
  have := w.fits
  have := w.charge
  rcases Nat.eq_zero_or_pos w.own with h|h
  · have := w.lists h
    omega
  · have := w.reserve h
    omega

theorem joint (n X Y b c B E price : Nat)
    (left : Witness n (X+Y) X B) (right : Witness n (X+Y) Y E)
    (hb : b ≤ B) (hc : c ≤ E)
    (bill : price + X + Y + b + c = 12*n) :
    54*n ≤ 7*price + 12*(B+E) := by
  have := side left
  have := side right
  omega

theorem twoSlots (X Y price : Nat) (left : Witness 2 (X+Y) X 0)
    (right : Witness 2 (X+Y) Y 0) (bill : price + X + Y = 24) :
    16 ≤ price := by
  have := joint 2 X Y 0 0 0 0 price left right (by decide) (by decide) (by omega)
  omega

theorem unrestricted (n X Y b c B E price : Nat)
    (optimum : X+Y ≤ 5*n) (cache : X+Y = 5*n → n ≤ b+c)
    (hb : b ≤ B) (hc : c ≤ E) (small : B+E < n)
    (bill : price + X + Y + b + c = 12*n) :
    7*n+1 ≤ price+B+E := by omega

end MathematicalInvention.HardClasses
