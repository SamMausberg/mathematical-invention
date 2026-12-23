import Std

/-!
# Equality after a common idempotent multiple

E is the additive endomorphism given by that multiple.
182.1 Stable sums
https://github.com/SamMausberg/mathematical-invention/blob/main/tex/reuse/stable-sums.tex#L18 · read:stable · Stable.obstruction
-/
namespace MathematicalInvention.Stable

variable {M : Type} [Add M] (E : M → M)
    (comm : ∀ a b : M, a+b = b+a)
    (assoc : ∀ a b c : M, a+b+c = a+(b+c))
    (map : ∀ a b, E (a+b) = E a + E b)
    (proj : ∀ a, E (E a) = E a)
    (idem : ∀ a, E a + E a = E a)

def stable (x : M) := E x + x

include map proj idem in
theorem recover (x : M) : E (stable E x) = E x := by
  unfold stable
  rw [map, proj, idem]

include map proj idem comm in
theorem criterion (x y : M) :
    stable E x = stable E y ↔ E x + x = E x + y ∧ E y + y = E y + x := by
  constructor
  · intro h
    have k := congrArg E h
    rw [recover E map proj idem, recover E map proj idem] at k
    unfold stable at h
    rw [k] at h ⊢
    exact ⟨h, h.symm⟩
  · rintro ⟨l,r⟩
    have hx := congrArg E l
    have hy := congrArg E r
    rw [map, proj, idem, map, proj] at hx hy
    rw [comm (E y) (E x)] at hy
    unfold stable
    rw [l, hx.trans hy.symm]

include map proj idem assoc in
theorem change (rest z x y : M)
    (l : stable E z = stable E x) (r : stable E z = stable E y) :
    rest + E z + x = rest + E z + y := by
  have a := congrArg E l
  have b := congrArg E r
  rw [recover E map proj idem, recover E map proj idem] at a b
  have h := l.symm.trans r
  unfold stable at h
  rw [← a, ← b] at h
  rw [assoc, assoc, h]

include map proj idem assoc in
theorem obstruction {P : Type} (π : M → P)
    (respects : ∀ x y, π x = π y → π (E x + x) = π (E y + y))
    (x y : M) (same : π x = π y) (bad : E x + x ≠ E x + y) :
    ∃ a b, stable E a = a ∧ stable E b = b ∧ π a = π b ∧ a ≠ b := by
  have fixed (u : M) : stable E (stable E u) = stable E u := by
    change E (stable E u) + stable E u = stable E u
    rw [recover E map proj idem]
    unfold stable
    rw [← assoc, idem]
  refine ⟨_, _, fixed x, fixed y, respects x y same, ?_⟩
  intro h
  have k := congrArg E h
  rw [recover E map proj idem, recover E map proj idem] at k
  unfold stable at h
  exact bad (by rw [h, k])

end MathematicalInvention.Stable
