import Std

/-!
# Two binary tables on a five-position restriction

For each possible first message z, τ z pairs colors in its fibre.
The other table at baseline has analogous matchings L. The tests
involving a repeated position imply commutation of these matchings.
97.2 Two successive pairs
https://github.com/SamMausberg/mathematical-invention/blob/main/tex/circuits/addition/forcing-addition.tex#L50 · colors:matchings · MatchingTables.addition
-/

namespace MathematicalInvention.MatchingTables

variable {C : Type} (o : C)

structure BooleanLaw (add : C → C → C) : Prop where
  unit : ∀ x, add x o = x
  square : ∀ x, add x x = o
  comm : ∀ x y, add x y = add y x
  assoc : ∀ x y z, add (add x y) z = add x (add y z)

/-- Maps commuting with a transitive family are determined at the origin. -/
theorem translations (L τ : C → C → C)
    (l0 : ∀ w, L w o = w) (t0 : ∀ z, τ z o = z)
    (inv : ∀ w x, L w (L w x) = x)
    (exchange : ∀ w z x, L w (τ z x) = τ z (L w x)) :
    BooleanLaw o L ∧ τ = L := by
  have assoc (a b c : C) : L (L a b) c = L a (L b c) := by
    calc
      _ = L (L a b) (τ c o) := by rw [t0]
      _ = τ c (L a b) := by rw [exchange, l0]
      _ = L a (L b (τ c o)) := by rw [exchange b, exchange a, l0]
      _ = _ := by rw [t0]
  have diag (a : C) : L a a = o := by simpa only [l0] using inv a o
  have comm (a b : C) : L a b = L b a := by
    symm
    calc
      _ = L (L a b) (L (L a b) (L b a)) := (inv _ _).symm
      _ = L a b := by rw [assoc a b (L b a), inv, diag, l0]
  refine ⟨⟨l0, diag, comm, assoc⟩, ?_⟩
  funext z x
  simpa only [l0, t0, comm x z] using (exchange x z o).symm

/-- T is the final decoder given the first and second messages.
W is the second message as a function of the next two colors.
The comparison of rows holds in either of the two wiring arrangements. -/
theorem addition (p g τ L : C → C → C) (W T : C → C → C → C)
    (t0 : ∀ z, τ z o = z) (l0 : ∀ w, L w o = w)
    (ti : ∀ z x, τ z (τ z x) = x)
    (li : ∀ w x, L w (L w x) = x)
    (pm : ∀ x y, τ (p x y) x = y) (gm : ∀ x y, L (g x y) x = y)
    (row : ∀ z x w, ∃ y, W z x y = w)
    (repeatX : ∀ z x y, T z (W z x y) x = τ z y)
    (repeatMate : ∀ z x y, T z (W z x y) (τ z x) = y)
    (compare : ∀ z a, ∃ w v, (∀ x y, T z v x = T z v y → x = y) ∧
      ∀ x, T z w x = T z v (L a x)) :
    BooleanLaw o g ∧ p = g ∧ L = g ∧ τ = g := by
  have swap (z w x : C) : T z w (τ z x) = τ z (T z w x) := by
    obtain ⟨y, rfl⟩ := row z x w
    rw [repeatMate, repeatX, ti]
  have exchange (a z x : C) : L a (τ z x) = τ z (L a x) := by
    obtain ⟨w, v, inj, eq⟩ := compare z a
    apply inj
    rw [← eq, swap, eq, swap]
  obtain ⟨law, rfl⟩ := translations o L τ l0 t0 li exchange
  have recover (h : C → C → C) (m : ∀ x y, τ (h x y) x = y) : h = τ := by
    funext x y
    calc
      h x y = τ x (τ x (h x y)) := (ti _ _).symm
      _ = τ x y := by rw [law.comm x (h x y), m]
  rw [recover g gm, recover p pm]
  exact ⟨law, rfl, rfl, rfl⟩

/-- When the first leg is unchanged, compare the row w to row zero. -/
theorem fixedLeg (g L τ B : C → C → C) (T : C → C → C → C)
    (diag : ∀ x, g x x = o) (mate : ∀ x w, g x (L w x) = w)
    (onto : ∀ z u, ∃ y, B z y = u)
    (test : ∀ z x y, T z (g x (B z y)) x = τ z y) :
    ∀ z w x, T z w x = T z o (L w x) := by
  intro z w x
  obtain ⟨y, hy⟩ := onto z (L w x)
  have a := test z x y
  have b := test z (L w x) y
  rw [hy, mate] at a
  rw [hy, diag] at b
  exact a.trans b.symm

end MathematicalInvention.MatchingTables
