import Std

/-!
# Column permutations from local interchanges

Outside maps may vary with the triple. The normalized columns
themselves do not. Regularity is expressed by unique transport.
142.1 From interchanges to a regular action
https://github.com/SamMausberg/mathematical-invention/blob/main/tex/duplicates/surplus/exact-factorization.tex#L9 · factor:action · ColumnAction.regular
-/
namespace MathematicalInvention.ColumnAction

variable {I X Y Z : Type}

theorem commute (R : I → X → Y) (e : I) (u : Y → X)
    (inv : ∀ y, R e (u y) = y)
    (test : ∀ i j, i ≠ e → j ≠ e → i ≠ j →
      ∃ A B C : Y → Z, Function.Injective A ∧
      (∀ x, A (R i x) = B (R e x)) ∧
      (∀ x, A (R j x) = C (R e x)) ∧
      (∀ x, B (R j x) = C (R i x)))
    (left : ∀ x, u (R e x) = x) (i j : I) (x : X) :
    u (R i (u (R j x))) = u (R j (u (R i x))) := by
  by_cases hi : i = e
  · simp [hi, left]
  by_cases hj : j = e
  · simp [hj, left]
  by_cases he : i = j
  · rw [he]
  obtain ⟨A,B,C,inj,ab,ac,bc⟩ := test i j hi hj he
  apply congrArg u
  apply inj
  rw [ab, ac, inv, inv, bc]

theorem determined (p : I → X → X) (o : X)
    (onto : ∀ x, ∃ i, p i o = x)
    (f g : X → X) (hf : ∀ i x, f (p i x) = p i (f x))
    (hg : ∀ i x, g (p i x) = p i (g x)) (atO : f o = g o) :
    f = g := by
  funext x
  obtain ⟨i,rfl⟩ := onto x
  rw [hf, hg, atO]

theorem regular (p : I → X → X) (o : X)
    (onto : ∀ x, ∃ i, p i o = x)
    (unique : Function.Injective (fun i => p i o))
    (comm : ∀ i j x, p i (p j x) = p j (p i x))
    (bij : ∀ i, Function.Injective (p i) ∧ ∀ x, ∃ y, p i y = x) :
    (∀ i j, ∃ k, p k = p i ∘ p j) ∧
    (∃ e, p e = id) ∧
    (∀ i, ∃ j, p i ∘ p j = id ∧ p j ∘ p i = id) ∧
    (∀ x y, ∃ i, p i x = y ∧ ∀ j, p j x = y → j = i) := by
  have prod (i j k : I) (x : X) :
      (p i ∘ p j) (p k x) = p k ((p i ∘ p j) x) := by
    simp only [Function.comp_apply]
    rw [comm j k, comm i k]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j
    obtain ⟨k,h⟩ := onto (p i (p j o))
    exact ⟨k, determined p o onto _ _ (comm k) (prod i j) h⟩
  · obtain ⟨e,h⟩ := onto o
    exact ⟨e, determined p o onto _ _ (comm e) (fun _ _ => rfl) h⟩
  · intro i
    obtain ⟨x,hx⟩ := (bij i).2 o
    obtain ⟨j,hj⟩ := onto x
    have h : p i ∘ p j = id :=
      determined p o onto _ _ (prod i j) (fun _ _ => rfl) (by simpa [hj] using hx)
    exact ⟨j,h,(funext (comm j i)).trans h⟩
  · intro x y
    obtain ⟨k,rfl⟩ := onto x
    obtain ⟨z,hz⟩ := (bij k).2 y
    obtain ⟨i,hi⟩ := onto z
    refine ⟨i, by rw [comm i k, hi, hz], ?_⟩
    intro j hj
    apply unique
    apply (bij k).1
    change p k (p j o) = p k (p i o)
    rw [comm k j, hj, hi, hz]

end MathematicalInvention.ColumnAction
