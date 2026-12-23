import Std

/-!
# Independent switches and a common completion

An integer coefficient of absolute value at most T can be realized
by switching a subset of T independent trials. The two runs then
give the same transcript. A common reserve cannot complete them to
different required answers.
108.2 Independent switches
https://github.com/SamMausberg/mathematical-invention/blob/main/tex/circuits/erasures/erasure-rules.tex#L55 · rules:switches · HiddenDifferences.separate
-/

namespace MathematicalInvention.HiddenDifferences

abbrev Count (C : Type) := C → Int

variable {C : Type}

/-- Each entry is the difference between the second and first option. -/
inductive Attains : List (Count C) → Count C → Prop where
  | nil : Attains [] (fun _ => 0)
  | keep {ds v} (d : Count C) : Attains ds v → Attains (d :: ds) v
  | flip {ds v} (d : Count C) : Attains ds v → Attains (d :: ds) (fun i => d i + v i)

theorem concatenate {ds es : List (Count C)} {u v : Count C}
    (a : Attains ds u) (b : Attains es v) : Attains (ds ++ es) (fun i => u i + v i) := by
  induction a with
  | nil => simpa using b
  | keep d _ ih => exact .keep d ih
  | flip d _ ih =>
    simp only [List.cons_append, Int.add_assoc]
    exact .flip d ih

theorem copies (d : Count C) (T n : Nat) (bound : n ≤ T) :
    Attains (List.replicate T d) (fun i => (n : Int) * d i) := by
  induction T generalizing n with
  | zero =>
    have : n = 0 := by omega
    simp only [this, Int.natCast_zero, Int.zero_mul, List.replicate_zero]
    exact .nil
  | succ t ih =>
    rw [List.replicate_succ]
    cases n with
    | zero => exact .keep d (ih 0 (Nat.zero_le _))
    | succ n =>
      have e : (fun i => ((n + 1 : Nat) : Int) * d i) =
          (fun i => d i + (n : Int) * d i) := by
        funext i
        rw [Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul, Int.add_comm]
      rw [e]
      exact .flip d (ih n (by omega))

def trials (T : Nat) (terms : List (Count C × Int)) :=
  terms.flatMap fun p => List.replicate T p.1

def value : List (Count C × Int) → Count C
  | [] => fun _ => 0
  | (d, k) :: terms => fun i => k * d i + value terms i

theorem realize (T : Nat) (terms : List (Count C × Int))
    (bounded : ∀ p ∈ terms, p.2.natAbs ≤ T) :
    ∃ u v, Attains (trials T terms) u ∧ Attains (trials T terms) v ∧
      ∀ i, u i - v i = value terms i := by
  induction terms with
  | nil => exact ⟨_, _, .nil, .nil, fun _ => rfl⟩
  | cons p tail ih =>
    obtain ⟨d, k⟩ := p
    obtain ⟨u, v, au, av, e⟩ := ih (fun p hp => bounded p (List.mem_cons_of_mem _ hp))
    have h : k.natAbs ≤ T := bounded (d, k) (by simp)
    have all := copies d T k.natAbs h
    have none := copies d T 0 (Nat.zero_le T)
    simp only [trials, List.flatMap_cons]
    by_cases pos : 0 ≤ k
    · refine ⟨_, _, concatenate all au, concatenate none av, fun i => ?_⟩
      have eq : (k.natAbs : Int) = k := by omega
      simp only [value, eq, Int.natCast_zero, Int.zero_mul]
      have := e i
      omega
    · refine ⟨_, _, concatenate none au, concatenate all av, fun i => ?_⟩
      have eq : (k.natAbs : Int) = -k := by omega
      simp only [value, eq, Int.neg_mul, Int.natCast_zero, Int.zero_mul]
      have := e i
      omega

/-- The baseline outside the reserve includes all first options.
The predicate on fill vectors encodes the available reserve positions.
Only the two erasure vectors used in the comparison need be feasible. -/
theorem separate (T : Nat) (terms : List (Count C × Int))
    (bounded : ∀ p ∈ terms, p.2.natAbs ≤ T)
    (base r l : Count C) (name : C → Count C) (erases fill : Count C → Prop)
    (answer : Count C → C)
    (correct : ∀ u, Attains (trials T terms) u → ∀ z, fill z →
      ∀ i a, erases a → (∀ j, base j + u j + z j = name i j + a j) → answer z = i)
    (first : erases r) (second : erases (fun j => r j + l j))
    (i k : C) (reserve : ∀ u, Attains (trials T terms) u →
      fill (fun j => name i j + r j - base j - u j))
    (witness : ∀ j, name i j - name k j = l j + value terms j) : i = k := by
  obtain ⟨u, v, au, av, e⟩ := realize T terms bounded
  have ok := reserve u au
  have one := correct u au _ ok i r first (by intro j; omega)
  have two := correct v av _ ok k _ second (by
    intro j
    have := e j
    have := witness j
    omega)
  exact one.symm.trans two

end MathematicalInvention.HiddenDifferences
