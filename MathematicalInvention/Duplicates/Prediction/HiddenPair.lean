import Std

/-!
# Counting successful guesses from a single sum

A list of distinct successful pairs injects into the answer alphabet.
Only cancellation on the left input and injectivity of the target
on the second input are needed.
118.2 One disclosed sum
https://github.com/SamMausberg/mathematical-invention/blob/main/tex/duplicates/prediction/unseen-words.tex#L31 · dup:pair · HiddenPair.count
-/

namespace MathematicalInvention.HiddenPair

theorem count {X Y G Z : Type} (report : X → Y → G)
    (cancel : ∀ y, Function.Injective (fun x => report x y))
    (target : Y → Z) (inj : Function.Injective target)
    (guess : G → Z) (alphabet : List G) (cover : ∀ g, g ∈ alphabet)
    (wins : List (X × Y)) (distinct : wins.Nodup)
    (right : ∀ p ∈ wins, guess (report p.1 p.2) = target p.2) :
    wins.length ≤ alphabet.length := by
  let encode (p : X × Y) := report p.1 p.2
  have nod : (wins.map encode).Nodup := by
    apply List.pairwise_map.mpr
    refine List.Pairwise.imp_of_mem ?_ distinct
    intro p q hp hq ne eq
    apply ne
    have same := inj ((right p hp).symm.trans ((congrArg guess eq).trans (right q hq)))
    apply Prod.ext _ same
    change report p.1 p.2 = report q.1 q.2 at eq
    rw [same] at eq
    exact cancel _ eq
  simpa using nod.length_le_of_subset (l₂ := alphabet) (fun _ _ => cover _)

end MathematicalInvention.HiddenPair
