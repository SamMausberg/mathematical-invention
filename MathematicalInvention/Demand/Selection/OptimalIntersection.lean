import Std

/-!
# Intersection of maximizing extra sets

Scale each exponential contribution by a common power of two.
194.1 Affordable maxima
https://github.com/SamMausberg/mathematical-invention/blob/main/tex/demand/selection/nested-requests.tex#L11 · sel:flag · Completion.intersection
-/
namespace MathematicalInvention.Completion

theorem shift (x y u v : Nat) (a : u ≤ y) (b : y ≤ x) (c : x+y ≤ u+v) :
    2^x + 2^y ≤ 2^u + 2^v := by
  let k := 2^(y-u)
  have e : 2^u*k = 2^y := by
    unfold k
    rw [← Nat.pow_add, Nat.add_sub_of_le a]
  have f : 2^x*k ≤ 2^v := by
    unfold k
    rw [← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have m : 2^u ≤ 2^x := Nat.pow_le_pow_right (by decide) (by omega)
  have n : 1 ≤ k := Nat.pow_pos (by decide)
  have g := Nat.mul_le_mul_right (k-1) m
  rw [Nat.mul_sub, Nat.mul_sub, Nat.mul_one, Nat.mul_one, e] at g
  have r : 2^x ≤ 2^x*k := Nat.le_mul_of_pos_right _ n
  omega

structure Term where
  a : Nat
  b : Nat
  union : Nat
  meet : Nat
  weight : Nat
  leA : union ≤ a
  leB : union ≤ b
  submod : a+b ≤ union+meet

theorem sum (l : List Term) :
    (l.map fun p => p.weight * 2^p.a).sum + (l.map fun p => p.weight * 2^p.b).sum ≤
    (l.map fun p => p.weight * 2^p.union).sum + (l.map fun p => p.weight * 2^p.meet).sum := by
  induction l with
  | nil => simp
  | cons p l ih =>
    have h : 2^p.a + 2^p.b ≤ 2^p.union + 2^p.meet := by
      rcases Nat.le_total p.b p.a with a|a
      · exact shift _ _ _ _ p.leB a p.submod
      · rw [Nat.add_comm (2^p.a)]
        exact shift _ _ _ _ p.leA a (by rw [Nat.add_comm]; exact p.submod)
    have e := Nat.mul_le_mul_left p.weight h
    rw [Nat.mul_add, Nat.mul_add] at e
    simp only [List.map_cons, List.sum_cons]
    omega

theorem intersection {X : Type} (score : X → Nat) (join meet : X → X → X)
    (supermod : ∀ a b, score a + score b ≤ score (join a b) + score (meet a b))
    (s : X) (best : ∀ a, score a ≤ score s)
    (others : List X) (win : ∀ a ∈ others, score a = score s) :
    score (others.foldl meet s) = score s := by
  induction others generalizing s with
  | nil => rfl
  | cons a l ih =>
    have h := win a (by simp)
    have u := supermod s a
    have v := best (join s a)
    have w := best (meet s a)
    have e : score (meet s a) = score s := by omega
    rw [List.foldl_cons, ← e]
    exact ih _ (fun x => by rw [e]; exact best x)
      (fun x hx => by rw [e]; exact win x (by simp [hx]))

end MathematicalInvention.Completion
