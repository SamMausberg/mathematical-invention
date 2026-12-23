import Std

/-!
# Minimal blocks and the sharp integer deficit
244.3 Sharp exception count
https://github.com/SamMausberg/mathematical-invention/blob/main/tex/reversible/cuts/sharp-inverse.tex#L59 · core:sharp · Deficit.sharp
-/

namespace MathematicalInvention.Deficit

theorem disjoint {A : Type} (block : (A → Prop) → Prop)
    (U V : A → Prop) (a b c : A)
    (ha : U a) (hb : U b) (hc : V c)
    (na : ¬ V a) (nb : ¬ V b) (nc : ¬ U c)
    (minimal : ∀ W, block W → W a → W b → ∀ x, U x → W x)
    (diff : (∃ x, U x ∧ V x) → (∃ x, U x ∧ ¬ V x) →
      (∃ x, V x ∧ ¬ U x) → block (fun x => U x ∧ ¬ V x)) :
    ∀ x, U x → ¬ V x := by
  intro x ux vx
  have d := diff ⟨x, ux, vx⟩ ⟨a, ha, na⟩ ⟨c, hc, nc⟩
  exact (minimal _ d ⟨ha, na⟩ ⟨hb, nb⟩ x ux).2 vx

theorem sharp (n e a count : Nat) (small : 2*e+1 < n) (free : 2*a ≤ e)
    (lower : 2^(n-e+a) ≤ count) (upper : count ≤ 2^(n-e+a) + 2^(e+1)) :
    let h := e-a
    e ≤ 2*h ∧ 2^(n-h) ≤ count ∧ count < 2^(n-h+1) ∧
      ∀ k ≤ n, 2^(n-k) ≤ count → k ≥ h := by
  have offset : n-(e-a) = n-e+a := by omega
  have b : 2^(e+1) < 2^(n-e+a) := Nat.pow_lt_pow_right (by decide) (by omega)
  have c : count < 2^(n-(e-a)+1) := by
    rw [offset, Nat.pow_succ]
    omega
  refine ⟨by omega, by rwa [offset], c, ?_⟩
  intro k _ hk
  apply Classical.byContradiction
  intro h
  have p : 2^(n-(e-a)+1) ≤ 2^(n-k) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

end MathematicalInvention.Deficit
