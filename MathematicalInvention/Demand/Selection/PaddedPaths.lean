import Std

/-!
# Counting padded traces and equality in the coefficient bound
215.2 Two counts on padded paths
https://github.com/SamMausberg/mathematical-invention/blob/main/tex/demand/selection/double-counting.tex#L35 · counts:paths · Paths.twoCounts
-/
namespace MathematicalInvention.Paths

variable {W : Type}

def count (skip : W → Nat) (words : List W) : Nat := (words.map skip).sum

theorem padded (words : List W) (skip : W → Nat) (s : Nat)
    (h : ∀ w ∈ words, skip w = s) : count skip words = words.length * s := by
  induction words with
  | nil => simp [count]
  | cons w ws ih =>
    have hw := h w (by simp)
    specialize ih (fun v hv => h v (by simp [hv]))
    simp only [count] at *
    simp [hw, ih, Nat.add_mul, Nat.add_comm]

theorem twoCounts (words cls : List W) (skip : W → Nat) (s : Nat)
    (h : ∀ w, skip w = s) :
    count skip words * cls.length = count skip cls * words.length := by
  rw [padded words skip s (fun w _ => h w), padded cls skip s (fun w _ => h w)]
  ac_rfl

structure Line where
  y : Int
  score : Int
  credit : Int
  cap : Int
  nonneg : 0 ≤ y
  bound : y ≤ cap
  pos : 0 < cap
  coeff : 0 ≤ credit

def loss (p M : Int) (l : Line) : Int :=
  l.y * M - l.y * l.score - (l.y-p)*l.credit

def endpoint (p M : Int) (l : Line) : Int :=
  l.cap * M - l.cap * l.score - (l.cap-p)*l.credit

theorem interpolate (l : Line) (p M : Int) :
    l.cap * loss p M l =
    l.y * endpoint p M l + (l.cap-l.y) * (p*l.credit) := by
  unfold loss endpoint
  grind

theorem lineBound (l : Line) (p M : Int) (hp : 0 < p) (e : 0 ≤ endpoint p M l) :
    0 ≤ loss p M l ∧ (0 < l.y → loss p M l = 0 → endpoint p M l = 0) := by
  have h := interpolate l p M
  have b := Int.mul_nonneg (Int.sub_nonneg.mpr l.bound)
    (Int.mul_nonneg (by omega : 0 ≤ p) l.coeff)
  have a := Int.mul_nonneg l.nonneg e
  constructor
  · by_cases hn : 0 ≤ loss p M l
    · exact hn
    have := Int.mul_neg_of_pos_of_neg l.pos (show loss p M l < 0 by omega)
    omega
  · intro hy hz
    by_cases he : endpoint p M l = 0
    · exact he
    have := Int.mul_pos hy (show 0 < endpoint p M l by omega)
    rw [hz, Int.mul_zero] at h
    omega

theorem exact (ls : List Line) (p M : Int) (hp : 0 < p)
    (e : ∀ l ∈ ls, 0 ≤ endpoint p M l) :
    0 ≤ (ls.map (loss p M)).sum ∧
    ((ls.map (loss p M)).sum = 0 → ∀ l ∈ ls, 0 < l.y → endpoint p M l = 0) := by
  induction ls with
  | nil => simp
  | cons l ls ih =>
    have a := lineBound l p M hp (e l (by simp))
    specialize ih (fun x hx => e x (by simp [hx]))
    simp only [List.map_cons, List.sum_cons]
    constructor
    · omega
    · intro h x hx hy
      rcases List.mem_cons.mp hx with rfl|hm
      · exact a.2 hy (by omega)
      · exact ih.2 (by omega) x hm hy

end MathematicalInvention.Paths
