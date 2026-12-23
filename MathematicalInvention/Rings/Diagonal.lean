import MathematicalInvention.Duplicates.Prediction.HiddenAnswers

/-!
# Repetition on a matching rectangle

A row and a column are attached to each successful trial. The endpoint
includes any independently varied partition recovered by the decoder.
156.2 Paired sums and repeated symbols
https://github.com/SamMausberg/mathematical-invention/blob/main/tex/rings/matching-and-join.tex#L72 · ring:diagonal · Diagonal.square
-/
namespace MathematicalInvention.Diagonal
open HiddenAnswers

variable {X S I L R D : Type} [DecidableEq S]

theorem frequent (out : X → S) (xs : List X) (syms : List S)
    (ne : syms ≠ []) (covered : ∀ x ∈ xs, out x ∈ syms) :
    ∃ s ∈ syms, xs.length ≤ syms.length * (xs.filter (fun x => decide (out x = s))).length := by
  let hit : S → X → Bool := fun s x => decide (out x = s)
  have lower (ys : List X) (sub : ys ⊆ xs) :
      ys.length ≤ (ys.map (fun x => (syms.filter (fun s => hit s x)).length)).sum := by
    induction ys with
    | nil => simp
    | cons x ys ih =>
      obtain ⟨hx,hy⟩ := List.cons_subset.mp sub
      have pos : 0 < (syms.filter (fun s => hit s x)).length :=
        List.length_pos_of_mem (a := out x) (by simp [hit,covered _ hx])
      have := ih hy
      rw [List.length_cons, List.map_cons, List.sum_cons]
      omega
  have best (ss : List S) (h : ss ≠ []) :
      ∃ s ∈ ss, ∀ a ∈ ss, score hit xs a ≤ score hit xs s := by
    induction ss with
    | nil => contradiction
    | cons z zs ih =>
      by_cases empty : zs = []
      · subst zs; exact ⟨z,by simp⟩
      obtain ⟨w,hw,top⟩ := ih empty
      by_cases le : score hit xs z ≤ score hit xs w
      · exact ⟨w, List.mem_cons_of_mem _ hw, fun a ha => (List.mem_cons.mp ha).elim
          (fun e => e.symm ▸ le) (top a)⟩
      · exact ⟨z,by simp, fun a ha => (List.mem_cons.mp ha).elim
          (fun e => by rw [e]; exact Nat.le_refl _) (fun m => Nat.le_trans (top a m) (by omega))⟩
  obtain ⟨s,hs,top⟩ := best syms ne
  have bound (ss : List S) (sub : ss ⊆ syms) :
      (ss.map (score hit xs)).sum ≤ ss.length * score hit xs s := by
    induction ss with
    | nil => simp
    | cons z zs ih =>
      obtain ⟨hz,ht⟩ := List.cons_subset.mp sub
      have := top z hz
      have := ih ht
      rw [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
      omega
  refine ⟨s, hs, ?_⟩
  have le := lower xs (fun _ h => h)
  rw [← counting hit syms xs] at le
  exact Nat.le_trans le (bound syms (fun _ h => h))

theorem square (g : L → R → S) (left : X → L) (right : X → R)
    (decode : S → Option D) (mid : X → I) (ends : X → D)
    (unique : ∀ x y, mid x = mid y → ends x = ends y → x = y)
    (diag : ∀ x, decode (g (left x) (right x)) = some (ends x))
    (miss : ∀ x y, mid x ≠ mid y → decode (g (left x) (right y)) = none)
    (xs : List X) (nd : xs.Nodup) (syms : List S) (ne : syms ≠ [])
    (covered : ∀ x ∈ xs, g (left x) (right x) ∈ syms) :
    ∃ s ∈ syms, ∃ ys : List X, ys.Nodup ∧ ys ⊆ xs ∧ xs.length ≤ syms.length * ys.length ∧
      ∀ x ∈ ys, ∀ y ∈ ys, ends x = ends y ∧ (g (left x) (right y) = s ↔ x = y) := by
  let out := fun x => g (left x) (right x)
  obtain ⟨s,hs,num⟩ := frequent out xs syms ne covered
  let keep := fun x => decide (out x = s)
  refine ⟨s, hs, xs.filter keep, nd.filter _, (fun _ h => (List.mem_filter.mp h).1), num, ?_⟩
  intro x hx y hy
  have same (z : X) (hz : z ∈ xs.filter keep) : out z = s :=
    of_decide_eq_true (List.mem_filter.mp hz).2
  have val (z : X) (hz : z ∈ xs.filter keep) : decode s = some (ends z) :=
    (congrArg decode (same z hz).symm).trans (diag z)
  have e := Option.some.inj ((val x hx).symm.trans (val y hy))
  refine ⟨e, ?_, ?_⟩
  · intro eq
    by_cases test : mid x = mid y
    · exact unique x y test e
    · have bad := miss x y test
      rw [eq, val x hx] at bad
      contradiction
  · intro eq
    subst y
    exact same x hx

end MathematicalInvention.Diagonal
