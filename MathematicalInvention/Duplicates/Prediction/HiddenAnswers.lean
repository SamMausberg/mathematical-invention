import Std

/-!
# Adaptive evidence and prediction on common tests

Finite tests can include the predictor's random seed. Each solver
faces the same test list, with repetitions allowed.
144.3 Indistinguishable answers
https://github.com/SamMausberg/mathematical-invention/blob/main/tex/duplicates/prediction/collision-detection.tex#L108 · collision:hidden · HiddenAnswers.worst
-/
namespace MathematicalInvention.HiddenAnswers

variable {Z Q A X : Type}

def replies (ask : List A → Q) (oracle : Q → A) : Nat → List A
  | 0 => []
  | n+1 =>
    let prev := replies ask oracle n
    oracle (ask prev) :: prev

theorem identical (ask : List A → Q) (ok : Q → Prop)
    (allowed : ∀ xs, ok (ask xs)) (a b : Q → A)
    (same : ∀ q, ok q → a q = b q) (n : Nat) :
    replies ask a n = replies ask b n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [replies, ih, same _ (allowed _)]

def score (hit : Z → X → Bool) (xs : List X) (z : Z) :=
  (xs.filter (hit z)).length

theorem counting (hit : Z → X → Bool) (zs : List Z) (xs : List X) :
    (zs.map (score hit xs)).sum =
    (xs.map (fun x => (zs.filter (fun z => hit z x)).length)).sum := by
  induction zs with
  | nil =>
    induction xs with
    | nil => rfl
    | cons x xs ih => simp only [List.map_nil, List.map_cons, List.sum_nil, List.sum_cons, List.filter_nil, List.length_nil, Nat.zero_add] at *; exact ih
  | cons z zs ih =>
    rw [List.map_cons, List.sum_cons, ih]
    clear ih
    induction xs with
    | nil => simp [score]
    | cons x xs h =>
      unfold score at *
      cases eq : hit z x <;> simp [eq] at * <;> omega

theorem worst (hit : Z → X → Bool) (zs : List Z) (nd : zs.Nodup)
    (ne : zs ≠ []) (xs : List X) (off : X → Bool)
    (sep : ∀ x, off x = false → ∀ i j, hit i x = true → hit j x = true → i = j) :
    ∃ z ∈ zs, zs.length * score hit xs z ≤
      (xs.filter off).length * zs.length + (xs.filter (fun x => !off x)).length := by
  have bound (ys : List X) :
      (ys.map (fun x => (zs.filter (fun z => hit z x)).length)).sum ≤
        (ys.filter off).length * zs.length + (ys.filter (fun x => !off x)).length := by
    induction ys with
    | nil => simp
    | cons x ys ih =>
      let wins := zs.filter (fun z => hit z x)
      cases eq : off x with
      | true =>
        have le : wins.length ≤ zs.length := List.length_filter_le _ _
        simp [eq, Nat.add_mul]
        unfold wins at le
        omega
      | false =>
        have le : wins.length ≤ 1 := by
          by_cases he : wins = []
          · simp [he]
          obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil _ he
          have n : wins.Nodup := nd.filter _
          have sub : wins ⊆ [i] := by
            intro j hj
            exact List.mem_singleton.mpr (sep x eq j i (List.mem_filter.mp hj).2
              (List.mem_filter.mp hi).2)
          exact n.length_le_of_subset sub
        simp [eq]
        unfold wins at le
        omega
  have low (us : List Z) (non : us ≠ []) :
      ∃ i ∈ us, ∀ j ∈ us, score hit xs i ≤ score hit xs j := by
    induction us with
    | nil => contradiction
    | cons a us ih =>
      by_cases e : us = []
      · subst us; exact ⟨a, by simp⟩
      obtain ⟨b,hb,le⟩ := ih e
      by_cases h : score hit xs a ≤ score hit xs b
      · exact ⟨a, by simp, fun j hj => (List.mem_cons.mp hj).elim
          (fun eq => by rw [eq]; exact Nat.le_refl _) (fun hj => Nat.le_trans h (le j hj))⟩
      · exact ⟨b, List.mem_cons_of_mem _ hb, fun j hj => (List.mem_cons.mp hj).elim
          (fun eq => by rw [eq]; omega) (le j)⟩
  obtain ⟨i,hi,le⟩ := low zs ne
  have floor (us : List Z) (sub : us ⊆ zs) :
      us.length * score hit xs i ≤ (us.map (score hit xs)).sum := by
    induction us with
    | nil => simp
    | cons j us ih =>
      obtain ⟨hj,hu⟩ := List.cons_subset.mp sub
      have := le j hj
      have := ih hu
      simp [Nat.add_mul]
      omega
  exact ⟨i,hi,Nat.le_trans (floor zs (by intro j h; exact h))
    ((counting hit zs xs).symm ▸ bound xs)⟩

end MathematicalInvention.HiddenAnswers
