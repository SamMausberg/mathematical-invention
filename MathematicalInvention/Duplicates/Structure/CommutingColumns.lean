import Std

/-!
# Commuting columns of a finite table

For each generator a strict majority of the states at the base point
come from commuting generators. Common commuting moves for triples
reach every state. These local assumptions imply pairwise commutation.
119.1 Commuting columns
https://github.com/SamMausberg/mathematical-invention/blob/main/tex/duplicates/structure/forced-arithmetic.tex#L12 · dup:commute · CommutingColumns.commute
-/

namespace MathematicalInvention.CommutingColumns

variable {X : Type}

def Comm (f g : X → X) := ∀ x, f (g x) = g (f x)

inductive Reach (allowed : (X → X) → Prop) (o : X) : X → Prop where
  | start : Reach allowed o o
  | step {x f} : Reach allowed o x → allowed f → Reach allowed o (f x)

theorem propagate {a b c : X → X} {o : X} (init : b (c o) = a o)
    {x : X} (h : Reach (fun f => Comm a f ∧ Comm b f ∧ Comm c f) o x) :
    b (c x) = a x := by
  induction h with
  | start => exact init
  | step _ comm ih => rw [comm.2.2, comm.2.1, comm.1, ih]

theorem overlap (all pts : List X) (exhausts : ∀ x, x ∈ all)
    (distinct : pts.Nodup) (many : all.length < 2 * pts.length)
    (b : X → X) (inj : Function.Injective b) :
    ∃ x ∈ pts, b x ∈ pts := by
  apply Classical.byContradiction
  intro miss
  have nod : (pts.map b).Nodup := List.pairwise_map.mpr
    (List.Pairwise.imp (fun ne eq => ne (inj eq)) distinct)
  have sep : (pts.map b ++ pts).Nodup := by
    refine List.nodup_append.mpr ⟨nod, distinct, ?_⟩
    intro a ha y hy eq
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
    exact miss ⟨x, hx, eq.symm ▸ hy⟩
  have bound := sep.length_le_of_subset (l₂ := all) (fun _ _ => exhausts _)
  simp only [List.length_append, List.length_map] at bound
  omega

theorem commute (generates : (X → X) → Prop) (o : X) (all : List X)
    (exhausts : ∀ x, x ∈ all)
    (perms : ∀ f, generates f → Function.Injective f ∧ Function.Surjective f)
    (many : ∀ a, generates a → ∃ pts : List X, pts.Nodup ∧ all.length < 2 * pts.length ∧
      ∀ x ∈ pts, ∃ c, generates c ∧ Comm a c ∧ c o = x)
    (common : ∀ a b c, generates a → generates b → generates c → ∀ x,
      Reach (fun f => Comm a f ∧ Comm b f ∧ Comm c f) o x)
    (a b : X → X) (ha : generates a) (hb : generates b) : Comm a b := by
  obtain ⟨pts, distinct, large, hit⟩ := many a ha
  obtain ⟨x, hx, hy⟩ := overlap all pts exhausts distinct large b (perms b hb).1
  obtain ⟨c, hc, ac, cx⟩ := hit _ hx
  obtain ⟨d, hd, ad, dy⟩ := hit _ hy
  have same (z : X) : b (c z) = d z :=
    propagate (by rw [cx, dy]) (common d b c hd hb hc z)
  intro z
  obtain ⟨t, rfl⟩ := (perms c hc).2 z
  rw [same, ad, ac, same]

end MathematicalInvention.CommutingColumns
