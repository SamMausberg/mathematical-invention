import Std

/-!
# Recovering every cell from three decoder error sets

For each ordered pair there are more trials than the combined
number of failures. The three decoders need not share an alphabet.
115.3 All joins
https://github.com/SamMausberg/mathematical-invention/blob/main/tex/circuits/addition/balanced-joins.tex#L192 · balanced:joins · JoinCells.addition
-/

namespace MathematicalInvention.JoinCells

theorem addition {T G X Y Z : Type} (add : G → G → G) (gate : X → Y → Z)
    (left : T → G) (right : T → G) (x : T → X) (y : T → Y)
    (a : X → G) (b : Y → G) (c : Z → G)
    (A B C : List T)
    (ha : ∀ t, t ∉ A → a (x t) = left t)
    (hb : ∀ t, t ∉ B → b (y t) = right t)
    (hc : ∀ t, t ∉ C → c (gate (x t) (y t)) = add (left t) (right t))
    (ia : Function.Injective a) (ib : Function.Injective b)
    (mass : ∀ u v, ∃ ts : List T, ts.Nodup ∧
      A.length + B.length + C.length < ts.length ∧
      ∀ t ∈ ts, left t = u ∧ right t = v)
    (u : X) (v : Y) : c (gate u v) = add (a u) (b v) := by
  obtain ⟨ts, nd, large, pair⟩ := mass (a u) (b v)
  have witness : ∃ t ∈ ts, t ∉ A ++ B ++ C := by
    apply Classical.byContradiction
    intro h
    have small := nd.length_le_of_subset (l₂ := A ++ B ++ C)
      (fun t ht => Classical.byContradiction fun bad => h ⟨t, ht, bad⟩)
    simp only [List.length_append] at small
    exact Nat.not_le_of_gt large small
  obtain ⟨t, ht, good⟩ := witness
  simp only [List.mem_append, not_or] at good
  obtain ⟨hu, hv⟩ := pair t ht
  have correct := hc t good.2
  rwa [ia ((ha t good.1.1).trans hu), ib ((hb t good.1.2).trans hv), hu, hv] at correct

end MathematicalInvention.JoinCells
