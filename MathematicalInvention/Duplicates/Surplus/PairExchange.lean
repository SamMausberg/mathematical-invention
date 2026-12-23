import MathematicalInvention.Identification.Recovery.FrequentDifferences

/-!
# Choosing and exchanging donor pairs

A translation has few excluded endpoints and few partner coincidences.
141.1 Exchange of two pairs
https://github.com/SamMausberg/mathematical-invention/blob/main/tex/duplicates/surplus/attainable-sums.tex#L7 · pool:exchange · PairExchange.exchange
-/
namespace MathematicalInvention.PairExchange
open FrequentDifferences
variable {X : Type}

theorem exchange (add : X → X → X) (assoc : ∀ a b c, add (add a b) c = add a (add b c))
    (partner shift : X → X) (inj : Function.Injective shift)
    (pool bad clash : List X) (nd : pool.Nodup)
    (bound : bad.length + clash.length < pool.length)
    (outside : ∀ x ∈ pool, shift x ∉ bad → shift x ∈ pool)
    (different : ∀ x ∈ pool, shift x ≠ x)
    (cover : ∀ x ∈ pool, shift x = partner x → x ∈ clash)
    (h d neg : X) (sums : ∀ x ∈ pool, add x (partner x) = h)
    (up : ∀ x, shift x = add d x)
    (down : ∀ x, x = add neg (shift x)) :
    ∃ x y, x ∈ pool ∧ y ∈ pool ∧ x ≠ y ∧ x ≠ partner y ∧
      add x (partner y) = add d h ∧ add y (partner x) = add neg h := by
  obtain ⟨ys,ny,good,size⟩ := losses pool nd bad shift inj
  have miss : ¬ ys ⊆ clash := by
    intro sub
    have := ny.length_le_of_subset sub
    omega
  obtain ⟨y,hy,hc⟩ : ∃ y ∈ ys, y ∉ clash := by
    apply Classical.byContradiction
    intro fail
    exact miss (fun {y} hy => Classical.byContradiction fun no => fail ⟨y,hy,no⟩)
  obtain ⟨mem,out⟩ := good y hy
  have hx := outside y mem out
  refine ⟨shift y,y,hx,mem,different y mem,fun eq => hc (cover y mem eq),?_,?_⟩
  · rw [up y, assoc, sums y mem]
  · exact (congrArg (fun t => add t (partner (shift y))) (down y)).trans
      ((assoc neg (shift y) (partner (shift y))).trans (congrArg (add neg) (sums _ hx)))

end MathematicalInvention.PairExchange
