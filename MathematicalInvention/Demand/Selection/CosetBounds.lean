import Std

/-!
# Weighted coset estimate and interpolation

Integer arithmetic after clearing common denominators.
192.1 Selection by arbitrary demand
https://github.com/SamMausberg/mathematical-invention/blob/main/tex/demand/selection/four-values.tex#L3 · sel:four · Cosets.largePair
-/
namespace MathematicalInvention.Cosets

def energy : List (Nat × Nat) → Nat
  | [] => 0
  | (w,q)::xs => w*q + energy xs

def mass : List (Nat × Nat) → Nat
  | [] => 0
  | (_,q)::xs => q + mass xs

theorem outside (D : Nat) (xs : List (Nat × Nat)) (h : ∀ p ∈ xs, p.1 ≤ D) :
    energy xs ≤ D * mass xs := by
  induction xs with
  | nil => simp [energy, mass]
  | cons p xs ih =>
    obtain ⟨w,q⟩ := p
    simp only [energy, mass, Nat.mul_add]
    exact Nat.add_le_add (Nat.mul_le_mul_right q (h (w,q) (by simp)))
      (ih (fun p hp => h p (by simp [hp])))

theorem estimate (D v u s total : Nat) (xs : List (Nat × Nat))
    (h : ∀ p ∈ xs, p.1 ≤ D)
    (parseval : s * (u*u + mass xs) = total) :
    s * (v*(u*u) + energy xs) ≤ s * (v*(u*u)) + D*(total - s*(u*u)) := by
  rw [Nat.mul_add] at parseval ⊢
  rw [← parseval, Nat.add_sub_cancel_left, Nat.mul_left_comm D]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left s (outside D xs h)) _

theorem square (x : Int) : 0 ≤ x*x := by
  rcases Int.le_total 0 x with h|h
  · exact Int.mul_nonneg h h
  · have he : -x * -x = x*x := by grind
    rw [← he]
    exact Int.mul_nonneg (by omega) (by omega)

theorem smallPair (A l x q : Int) (lo : l ≤ A) (hi : A ≤ 2*l) :
    4*(q-x)*(A*x-l*q) ≤ x*q*(A-l) := by
  have h₁ := Int.mul_nonneg (show 0 ≤ 2*l-A by omega)
    (square (x-q))
  have h₂ := Int.mul_nonneg (show 0 ≤ A-l by omega)
    (square (16*x-11*q))
  have h₃ := Int.mul_nonneg (show 0 ≤ A-l by omega)
    (square q)
  have eq : 32*(x*q*(A-l)-4*(q-x)*(A*x-l*q)) =
      128*((2*l-A)*((x-q)*(x-q))) +
      (A-l)*((16*x-11*q)*(16*x-11*q)) + 7*((A-l)*(q*q)) := by
    grind
  omega

def charge (b c t : Int) := min (2*t) (t + 3*(b-c))
def left (b c t : Int) := max 0 (6*b - charge b c t)
def right (b c t : Int) := max 0 (6*c - (2*t - charge b c t))

theorem interpolate (b c t z : Int) (hc : 0 ≤ c) (h : c ≤ b) (ht : 0 < t)
    (hz : 0 < z) (pair : 30*(b+c) ≤ 12*z + 10*t) :
    0 ≤ charge b c t ∧ charge b c t ≤ 2*t ∧
    5*(left b c t + right b c t) ≤ 12*z ∧
    (5*left b c t > 6*z → charge b c t = 2*t ∧ left b c t = 6*b - 2*t) ∧
    5*right b c t ≤ 6*z := by
  unfold left right charge
  omega

theorem residual (x y z a b c t r : Int)
    (hx : 5*x ≤ 12*r) (hy : 5*y ≤ 12*r) (hz : 5*z ≤ 12*r)
    (x' : 5*x > 6*r → x = 6*a - 2*t)
    (y' : 5*y > 6*r → y = 6*b - 2*t)
    (z' : 5*z > 6*r → z = 6*c - 2*t)
    (plane : a+b+c ≤ r+t) : x+y+z ≤ 6*r := by
  omega


def clip (g l y : Int) := min (g-y) (min (2*max y 0) l)
def rem (s g l y : Int) := s*y-(s-4)*clip g l y

theorem atEight (g l Z x y : Int) (hg : 0 ≤ g) (h : g ≤ 2*l)
    (hZ : Z ≤ g) (hx : x ≤ Z) (hy : y ≤ Z) (hp : x+y ≤ g-Z) :
    x+y ≤ clip g l x + clip g l y ∧
    rem 8 g l x + rem 8 g l y ≤ (if 2*Z ≤ g then 2*g else 4*(g-Z)) := by
  unfold rem clip
  split <;> omega

theorem largePair (s g l Z x y : Int) (hs : 8 ≤ s)
    (hg : 0 ≤ g) (h : g ≤ 2*l) (hZ : Z ≤ g)
    (hx : x ≤ Z) (hy : y ≤ Z) (hp : x+y ≤ g-Z) :
    rem s g l x + rem s g l y ≤ (if 2*Z ≤ g then 2*g else 4*(g-Z)) := by
  obtain ⟨a,b⟩ := atEight g l Z x y hg h hZ hx hy hp
  refine Int.le_trans ?_ b
  have eq : rem 8 g l x + rem 8 g l y - (rem s g l x + rem s g l y) =
      (s-8) * ((clip g l x + clip g l y) - (x+y)) := by
    unfold rem
    grind
  have pos := Int.mul_nonneg (show 0 ≤ s-8 by omega)
    (show 0 ≤ (clip g l x + clip g l y) - (x+y) by omega)
  omega

end MathematicalInvention.Cosets
