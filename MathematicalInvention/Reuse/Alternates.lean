import Std

/-!
# Good pairs on a chain

Name the two count-two states false on the all-A run and true for the
other state. True as a letter means B.
183.1 Intermediate width
https://github.com/SamMausberg/mathematical-invention/blob/main/tex/reuse/three-letter-costs.tex#L10 · read:four · Alternates.invisible
-/
namespace MathematicalInvention.Alternates

abbrev Step := Bool → Bool → Bool

def Good (f g : Step) : Prop :=
  f false false = false ∧ g false false = false ∧
  g (f false true) false ≠ false ∧ g false true ≠ false ∧
  g (f false true) true ≠ false

theorem pair {f g : Step} (ok : Good f g) :
    f false true = true ∧ ∀ b, g true b = true := by
  obtain ⟨_,ga,ba,_,bb⟩ := ok
  have alt : f false true = true := by
    cases h : f false true with
    | false => rw [h, ga] at ba; contradiction
    | true => rfl
  rw [alt] at ba bb
  exact ⟨alt, by intro b; cases b <;> simp_all⟩

inductive Run : Step → List Step → Prop where
  | last : Run f []
  | more : Good f g → Run g gs → Run f (g::gs)

def trace : Bool → List Step → (Nat → Bool) → List Bool
  | _, [], _ => []
  | s, g::gs, x => g s (x 0) :: trace (g s (x 0)) gs (fun i => x (i+1))

theorem hidden {f : Step} {gs : List Step} (ok : Run f gs)
    (x : Nat → Bool) : trace true gs x = List.replicate gs.length true := by
  induction ok generalizing x with
  | last => rfl
  | more h _ ih =>
    rw [trace, (pair h).2, ih, List.length_cons, List.replicate_succ]

theorem invisible {f g : Step} {gs : List Step} (ok : Good f g)
    (tail : Run g gs) (x y : Nat → Bool) :
    trace (f false true) (g::gs) x = trace (f false true) (g::gs) y := by
  have h := Run.more ok tail
  rw [(pair ok).1, hidden h, hidden h]

end MathematicalInvention.Alternates
