import MathematicalInvention.Reuse.StableSums

/-!
# Group tests from the stable map

E is the additive projection defined by a common idempotent multiple.
206.1 Stable information
https://github.com/SamMausberg/mathematical-invention/blob/main/tex/reading/exponents/stable-information.tex#L24 · price:stable · Background.fibers
-/
namespace MathematicalInvention.Background

open Stable

variable {M : Type} [Add M] (E : M → M)
    (comm : ∀ a b : M, a+b = b+a)
    (assoc : ∀ a b c : M, a+b+c = a+(b+c))
    (map : ∀ a b, E (a+b) = E a + E b)
    (proj : ∀ a, E (E a) = E a)
    (idem : ∀ a, E a + E a = E a)

def tests [DecidableEq M] (x m : M) : Option M :=
  if m + E x = m then some (m+x) else none

include assoc in
theorem translate (m x y : M) (a : m+E x=m) (h : E x+x = E x+y) : m+x = m+y := by
  calc
    _ = m + (E x+x) := by rw [← assoc, a]
    _ = m + (E x+y) := by rw [h]
    _ = _ := by rw [← assoc, a]

include idem in
theorem atSelf [DecidableEq M] (x y : M) (h : tests E x = tests E y) :
    E x + x = E x + y := by
  have a := congrFun h (E x)
  simp only [tests, idem, if_true] at a
  split at a
  · exact Option.some.inj a
  · contradiction

include comm assoc map proj idem in
theorem fibers [DecidableEq M] (x y : M) :
    tests E x = tests E y ↔ stable E x = stable E y := by
  constructor
  · intro h
    exact (criterion E comm map proj idem x y).mpr
      ⟨atSelf E idem x y h, atSelf E idem y x h.symm⟩
  · intro h
    have k := congrArg E h
    rw [recover E map proj idem, recover E map proj idem] at k
    funext m
    unfold tests
    rw [← k]
    split
    · rename_i a
      rw [translate E assoc m x y a ((criterion E comm map proj idem x y).mp h).1]
    · rfl

include assoc comm in
theorem sameIdeal (a b u v x : M) (l : a+u=b) (r : b+v=a) :
    (a+E x=a ↔ b+E x=b) := by
  have changeAt (m z : M) (h : m + E x = m) :
      m + z + E x = m + z := by
    rw [assoc, comm z, ← assoc, h]
  constructor
  · intro h
    rw [← l]
    exact changeAt a u h
  · intro h
    rw [← r]
    exact changeAt b v h

end MathematicalInvention.Background
