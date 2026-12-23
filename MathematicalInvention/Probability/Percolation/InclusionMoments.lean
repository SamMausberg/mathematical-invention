import Std

/-!
# Independence of restrictions

Masks encode subsets of a finite edge set. A closed mask specifies
required closures. Each mask in the second argument of pattern must
fail its inclusion test. Single-bit masks specify required openings.
The factorization uses unnormalized masses of total weight W.
43.1 Inclusion moments
https://github.com/SamMausberg/mathematical-invention/blob/main/tex/probability/percolation/six-cycle.tex#L11 · cycle:moments · InclusionMoments.factor
-/

namespace MathematicalInvention.InclusionMoments
open Lean.Grind

def hit (s x : Nat) : Nat := if s &&& x = s then 1 else 0

def pattern (s : Nat) : List Nat → Nat → Nat
  | [], x => hit s x
  | t :: ts, x => if t &&& x = t then 0 else pattern s ts x

private theorem both (s t x : Nat) :
    (s ||| t) &&& x = s ||| t ↔ s &&& x = s ∧ t &&& x = t := by
  constructor
  · intro h
    have h' (i : Nat) := congrArg (fun n => n.testBit i) h
    constructor <;> apply Nat.eq_of_testBit_eq <;> intro i <;>
      specialize h' i <;> simp only [Nat.testBit_and, Nat.testBit_or] at * <;> grind
  · rintro ⟨a,b⟩
    rw [Nat.and_or_distrib_right, a, b]

private theorem split (s t : Nat) (ts : List Nat) (x : Nat) :
    pattern s ts x = pattern s (t :: ts) x + pattern (s ||| t) ts x := by
  induction ts with
  | nil => simp only [pattern, hit, both]; split <;> split <;> simp_all
  | cons a as ih =>
    simp only [pattern] at *
    split <;> split <;> grind

variable {R : Type} [CommRing R]
variable (E : (Nat → Nat) → R)
  (add : ∀ f g, E (fun x => f x + g x) = E f + E g)
  (W : R)

include add in
private theorem extend (L : Nat → Prop) (union : ∀ i j, L i → L j → L (i ||| j))
    (f : Nat → Nat)
    (base : ∀ i, L i → W * E (fun x => hit i x * f x) = E (hit i) * E f)
    (s : Nat) (hs : L s) (ts : List Nat) (ht : ∀ j ∈ ts, L j) :
    W * E (fun x => pattern s ts x * f x) = E (pattern s ts) * E f := by
  induction ts generalizing s with
  | nil => exact base s hs
  | cons t ts ih =>
    have h : ∀ j ∈ ts, L j := fun j hj => ht j (by simp [hj])
    have h₁ := ih s hs h
    have h₂ := ih (s ||| t) (union _ _ hs (ht t (by simp))) h
    have a : pattern s ts = fun x =>
        pattern s (t :: ts) x + pattern (s ||| t) ts x := funext (split s t ts)
    rw [a] at h₁
    simp only [Nat.add_mul, add] at h₁
    grind

include add in
theorem factor (L M : Nat → Prop)
    (left : ∀ i j, L i → L j → L (i ||| j))
    (right : ∀ i j, M i → M j → M (i ||| j))
    (ind : ∀ i j, L i → M j → W * E (hit (i ||| j)) = E (hit i) * E (hit j))
    (s t : Nat) (hs : L s) (ht : M t)
    (a b : List Nat) (ha : ∀ i ∈ a, L i) (hb : ∀ i ∈ b, M i) :
    W * E (fun x => pattern s a x * pattern t b x) =
      E (pattern s a) * E (pattern t b) := by
  apply extend E add W L left _ _ s hs a ha
  intro i hi
  rw [show (fun x => hit i x * pattern t b x) =
    fun x => pattern t b x * hit i x from funext fun _ => Nat.mul_comm _ _,
    CommSemiring.mul_comm (E (hit i))]
  apply extend E add W M right _ _ t ht b hb
  intro j hj
  have h : (fun x => hit j x * hit i x) = hit (i ||| j) := by
    funext x
    simp only [hit, both]; split <;> split <;> simp_all
  rw [h, ind _ _ hi hj, CommSemiring.mul_comm (E (hit i))]

end MathematicalInvention.InclusionMoments
