import Std

/-!
# Incompatible histories at matching states

Clean and failed states are predicates across time. A selected continuation
has its own target and starts by excluding every other clean target.
202.2 Complete multipartite graphs
https://github.com/SamMausberg/mathematical-invention/blob/main/tex/masks/colorings/multipartite-graphs.tex#L38 · mask:parts · Splicing.unique
-/
namespace MathematicalInvention.Splicing

variable {X S : Type} (clean failed : X → S → Prop)
    (disjoint : ∀ x s, clean x s → failed x s → False)
    (step : X → S → S → Prop)
    (exclude : ∀ x y a b, x ≠ y → clean x a → step y a b → failed x b)
    (persist : ∀ x y a b, failed x a → step y a b → failed x b)

inductive Path (step : X → S → S → Prop) : S → List X → S → Prop
  | nil (s) : Path step s [] s
  | next {s t u y ys} : step y s t → Path step t ys u → Path step s (y::ys) u

include persist in
theorem irreversible {x : X} {a b : S} {l : List X}
    (p : Path step a l b) (bad : failed x a) : failed x b := by
  induction p with
  | nil => exact bad
  | next h _ ih => exact ih (persist _ _ _ _ bad h)

include disjoint exclude persist in
theorem unique {x y : X} {a b : S} {l : List X}
    (start : clean x a) (finish : clean x b)
    (p : Path step a (y::l) b) : x = y := by
  cases p with
  | next h q =>
    apply Classical.byContradiction
    intro ne
    exact disjoint _ _ finish (irreversible failed step persist q (exclude _ _ _ _ ne start h))

include disjoint exclude persist in
theorem cycle (self : ∀ x a b, clean x a → step x a b → clean x b)
    {x : X} {a b : S} {l : List X}
    (start : clean x a) (finish : clean x b)
    (p : Path step a l b) : ∀ y ∈ l, x = y := by
  induction p with
  | nil => simp
  | next h q ih =>
    have e := unique clean failed disjoint step exclude persist start finish (.next h q)
    subst_vars
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hmem
    · rfl
    · exact ih (self _ _ _ start h) finish y hmem

end MathematicalInvention.Splicing
