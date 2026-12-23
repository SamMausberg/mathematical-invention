import Std

/-! # 1.3 Separation by cuts

https://github.com/SamMausberg/mathematical-invention/blob/main/tex/matrices/counts/interval-deletions.tex#L45 · del:cuts · Cuts.Record.separation_by_cuts

Products act from right to left. A reset returns the initial state on
acceptance and the absorbing state on rejection. No linearity is assumed.
-/

namespace MathematicalInvention.Cuts

universe u
variable {X : Type u} {m : Nat}

/-- Cut states and tests. Only the diagonal and the entries above it are specified. -/
structure System (m : Nat) (X : Type u) where
  zero : X
  state : Fin (m + 1) → X
  test : Fin (m + 1) → X → Bool
  reject : ∀ i, test i zero = false
  intact : ∀ i, test i (state i) = true
  deleted : ∀ i j, i < j → test i (state j) = false

namespace System

variable (s : System m X)

/-- Transfer from input test j to output state i. -/
def transfer (i j : Fin (m + 1)) (x : X) : X :=
  if s.test j x then s.state i else s.zero

/-- Surround a transfer by a retained prefix and suffix. -/
def observe (F : X → X) (a b : Fin (m + 1)) : Bool :=
  s.test a (F (s.state b))

theorem aligned (i j l : Fin (m + 1)) :
    s.transfer i j ∘ s.transfer j l = s.transfer i l := by
  funext x
  cases h : s.test l x <;> simp [transfer, h, s.intact, s.reject]

theorem gap (i j k l : Fin (m + 1)) (h : j < k) :
    s.transfer i j ∘ s.transfer k l = fun _ => s.zero := by
  funext x
  cases hx : s.test l x <;> simp [transfer, hx, s.deleted j k h, s.reject]

theorem positive (i j : Fin (m + 1)) :
    s.observe (s.transfer i j) i j = true := by
  simp [observe, transfer, s.intact]

theorem negative (i j a b : Fin (m + 1)) (h : a < i ∨ j < b) :
    s.observe (s.transfer i j) a b = false := by
  rcases h with h | h
  · cases hx : s.test j (s.state b) <;>
      simp [observe, transfer, hx, s.deleted a i h, s.reject]
  · simp [observe, transfer, s.deleted j b h, s.reject]

/-- Either of two proposed transfers can supply the distinguishing context.
The choice only uses the order of the cuts. -/
theorem separate (i j k l : Fin (m + 1)) (h : (i, j) ≠ (k, l)) :
    (s.observe (s.transfer i j) i j = true ∧
      s.observe (s.transfer k l) i j = false) ∨
    (s.observe (s.transfer k l) k l = true ∧
      s.observe (s.transfer i j) k l = false) := by
  by_cases h₁ : i < k ∨ l < j
  · exact Or.inl ⟨s.positive i j, s.negative k l i j h₁⟩
  · have h₂ : k < i ∨ j < l := by
      apply Decidable.byContradiction
      intro hn
      have h₃ : i = k := by omega
      have h₄ : j = l := by omega
      exact h (Prod.ext h₃ h₄)
    exact Or.inr ⟨s.positive k l, s.negative i j k l h₂⟩

theorem transfer_injective :
    Function.Injective (fun p : Fin (m + 1) × Fin (m + 1) => s.transfer p.1 p.2) := by
  rintro ⟨i,j⟩ ⟨k,l⟩ heq
  change s.transfer i j = s.transfer k l at heq
  apply Decidable.byContradiction
  intro h
  rcases s.separate i j k l h with ⟨p,q⟩ | ⟨p,q⟩
  · rw [heq, q] at p
    contradiction
  · rw [heq, p] at q
    contradiction

end System

/-- Evaluate a word of endomorphisms with the rightmost factor acting first. -/
def run (w : List (X → X)) (x : X) : X :=
  w.foldr (fun a y => a y) x

theorem run_append (v w : List (X → X)) (x : X) :
    run (v ++ w) x = run v (run w x) := by
  simp [run]

theorem run_zero {z : X} {w : List (X → X)} (h : ∀ a ∈ w, a z = z) :
    run w z = z := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change a (run w z) = z
    rw [ih (fun b hb => h b (List.mem_cons_of_mem a hb))]
    exact h a (by simp)

/-- One accepted word for which every nonempty interval deletion fails. -/
structure Record (X : Type u) where
  word : List (X → X)
  zero : X
  seed : X
  test : X → Bool
  reject : test zero = false
  absorbing : ∀ a ∈ word, a zero = zero
  accepted : test (run word seed) = true
  deletion : ∀ i j : Nat, i < j → j ≤ word.length →
    test (run (word.take i ++ word.drop j) seed) = false

namespace Record

variable (r : Record X)

def cuts : System r.word.length X where
  zero := r.zero
  state i := run (r.word.drop i.val) r.seed
  test j x := r.test (run (r.word.take j.val) x)
  reject i := by
    rw [run_zero (fun a ha => r.absorbing a (List.mem_of_mem_take ha))]
    exact r.reject
  intact i := by
    rw [← run_append, List.take_append_drop]
    exact r.accepted
  deleted i j h := by
    rw [← run_append]
    exact r.deletion i.val j.val h (by omega)

def reset (x : X) : X := if r.test x then r.seed else r.zero

/-- A piece assembled from a suffix, the reset, and a prefix. -/
def piece (i j : Fin (r.word.length + 1)) : X → X :=
  run (r.word.drop i.val) ∘ r.reset ∘ run (r.word.take j.val)

theorem piece_eq_transfer (i j : Fin (r.word.length + 1)) :
    r.piece i j = r.cuts.transfer i j := by
  funext x
  have hz : run (r.word.drop i.val) r.zero = r.zero :=
    run_zero (fun a ha => r.absorbing a (List.mem_of_mem_drop ha))
  cases h : r.test (run (r.word.take j.val) x) <;>
    simp [piece, reset, System.transfer, cuts, h, hz]

/-- All (m + 1)^2 serial pieces are distinguished by the original cuts. -/
theorem pieces_distinguished :
    Function.Injective (fun p : Fin (r.word.length + 1) × Fin (r.word.length + 1) =>
      r.cuts.observe (r.piece p.1 p.2)) := by
  rintro ⟨i,j⟩ ⟨k,l⟩ heq
  change r.cuts.observe (r.piece i j) = r.cuts.observe (r.piece k l) at heq
  rw [r.piece_eq_transfer, r.piece_eq_transfer] at heq
  apply Decidable.byContradiction
  intro h
  rcases r.cuts.separate i j k l h with ⟨p,q⟩ | ⟨p,q⟩
  · rw [heq, q] at p
    contradiction
  · rw [heq, p] at q
    contradiction

/-- Both product laws and the two possible distinguishing positions, for
pieces of the given word. -/
theorem separation_by_cuts (i j k l : Fin (r.word.length + 1)) :
    r.piece i j ∘ r.piece j l = r.piece i l ∧
    (j < k → r.piece i j ∘ r.piece k l = fun _ => r.zero) ∧
    ((i, j) ≠ (k, l) →
      r.cuts.observe (r.piece i j) i j ≠ r.cuts.observe (r.piece k l) i j ∨
      r.cuts.observe (r.piece i j) k l ≠ r.cuts.observe (r.piece k l) k l) := by
  simp only [piece_eq_transfer]
  refine ⟨r.cuts.aligned i j l, r.cuts.gap i j k l, ?_⟩
  intro h
  rcases r.cuts.separate i j k l h with ⟨p, q⟩ | ⟨p, q⟩
  · left
    simp [p, q]
  · right
    simp [p, q]

end Record
end MathematicalInvention.Cuts
