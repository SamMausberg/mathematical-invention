import Std

/-!
# Random omissions of terminal groups

The two loads are the load of a section and twice the mass of the
auxiliary transfers, grouped by terminal. An omitted transfer can
use three links in place of one.
91.1 Terminal evaluation
https://github.com/SamMausberg/mathematical-invention/blob/main/tex/routing/measurements/spanning-lists.tex#L8 · locality:inverse · Omissions.inverse
-/

open Std Lean.Grind

namespace MathematicalInvention.Omissions

variable {R G J : Type} [CommRing R]

def total (l : List G) (f : G → R) := (l.map f).sum

def removed (l : List G) (mask : J → G → R) (v : G → R) (j : J) :=
  total l fun g => mask j g * v g

def average (rows : List J) (a f : J → R) :=
  total rows fun j => a j * f j

private theorem cons (i : G) (l : List G) (f : G → R) :
    total (i::l) f = f i + total l f := by simp [total]

private theorem affine (rows : List J) (a f : J → R) (b c : R) :
    average rows a (fun j => b + c * f j) =
    b * total rows a + c * average rows a f := by
  unfold average
  induction rows with
  | nil => simp [total]; grind
  | cons j rows ih => rw [cons, cons, cons, ih]; grind

private theorem linear (rows : List J) (a f g : J → R) (c : R) :
    average rows a (fun j => c * f j + g j) =
    c * average rows a f + average rows a g := by
  unfold average
  induction rows with
  | nil => simp [total]; grind
  | cons j rows ih => rw [cons, cons, cons, ih]; grind

theorem incidence (l : List G) (rows : List J) (a : J → R)
    (mask : J → G → R) (v : G → R) (p : R)
    (freq : ∀ g ∈ l, average rows a (fun j => mask j g) = p) :
    average rows a (removed l mask v) = p * total l v := by
  induction l with
  | nil =>
    have z : ∀ t : List J, average t a (fun _ => (0 : R)) = 0 := by
      intro t
      unfold average
      induction t with
      | nil => rfl
      | cons i t ih => rw [cons, ih]; grind
    have h : removed [] mask v = fun _ => 0 := by funext j; rfl
    rw [h, z]
    simp [total]; grind
  | cons i t ih =>
    have h : removed (i::t) mask v =
        fun j => v i * mask j i + removed t mask v j := by
      funext j
      unfold removed
      rw [cons]
      grind
    have hh := ih (fun g hg => freq g (by simp [hg]))
    rw [h, linear rows a (fun j => mask j i) (removed t mask v) (v i),
      hh, freq i (by simp), cons]
    grind

variable [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

private theorem compare (rows : List J) (a f g : J → R)
    (pos : ∀ j ∈ rows, 0 ≤ a j) (h : ∀ j ∈ rows, f j ≤ g j) :
    average rows a f ≤ average rows a g := by
  unfold average
  induction rows with
  | nil => exact le_refl _
  | cons i t ih =>
    have h1 := ih (fun j hj => pos j (by simp [hj])) (fun j hj => h j (by simp [hj]))
    have h2 := OrderedRing.mul_le_mul_of_nonneg_left (h i (by simp)) (pos i (by simp))
    rw [cons, cons]
    grind

theorem inverse (l : List G) (rows : List J) (a : J → R) (mask : J → G → R)
    (v t : G → R) (p δ w d : R)
    (pos : ∀ j ∈ rows, 0 ≤ a j) (unit : total rows a = 1)
    (freq : ∀ g ∈ l, average rows a (fun j => mask j g) = p)
    (hp : 0 ≤ p) (hd : 0 ≤ δ)
    (load : w ≤ total l v) (moves : total l t ≤ w+d)
    (estimate : ∀ j ∈ rows, removed l mask v j ≤
       (1+δ)*d + 4*δ*total l t + 8*δ*removed l mask t j) :
    (p - 4*δ*(1+2*p))*w ≤ (1+δ + 4*δ*(1+2*p))*d := by
  have bound := compare rows a (removed l mask v)
    (fun j => (1+δ)*d + 4*δ*total l t + 8*δ*removed l mask t j) pos estimate
  rw [incidence l rows a mask v p freq,
    affine rows a (removed l mask t) ((1+δ)*d + 4*δ*total l t) (8*δ),
    incidence l rows a mask t p freq, unit] at bound
  have first := OrderedRing.mul_le_mul_of_nonneg_left load hp
  have h := OrderedRing.mul_nonneg hd (show 0 ≤ 1+2*p by grind)
  have last := OrderedRing.mul_le_mul_of_nonneg_left moves h
  grind

end MathematicalInvention.Omissions
