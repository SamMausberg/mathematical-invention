import Std

/-!
# Independent sets in a graph of confusable presentations

The finite inequality allows repeated edges and arbitrary integral
scaling of degrees. It precedes averaging over the questions.
122.2 Protected laws
https://github.com/SamMausberg/mathematical-invention/blob/main/tex/identification/design/known-law-sampling.tex#L44 · law:protected · ProtectedLaws.bound
-/

namespace MathematicalInvention.ProtectedLaws

variable {V : Type} [DecidableEq V]

def signed (keep : V → Bool) (v : V) (n : Int) : Int :=
  if keep v then n else -n

def total (vs : List V) (f : V → Int) := (vs.map f).sum

def degree (edges : List (V × V)) (v : V) : Int :=
  match edges with
  | [] => 0
  | (x,y) :: rest => (if v = x then 1 else 0) + (if v = y then 1 else 0) + degree rest v

omit [DecidableEq V] in
theorem plus (vs : List V) (f g : V → Int) :
    total vs (fun v => f v + g v) = total vs f + total vs g := by
  induction vs with
  | nil => simp [total]
  | cons v vs ih => simp only [total, List.map_cons, List.sum_cons] at *; omega

theorem point (vs : List V) (nd : vs.Nodup) (x : V) (f : V → Int) :
    total vs (fun v => if v = x then f v else 0) = if x ∈ vs then f x else 0 := by
  induction vs with
  | nil => simp [total]
  | cons v vs ih =>
    obtain ⟨out, tail⟩ := List.nodup_cons.mp nd
    specialize ih tail
    simp only [total, List.map_cons, List.sum_cons] at *
    rw [ih]
    by_cases eq : v = x
    · subst v; simp [out]
    · simp [eq, Ne.symm eq]

theorem incidence (vs : List V) (nd : vs.Nodup) (cover : ∀ v, v ∈ vs)
    (edges : List (V × V)) (keep : V → Bool)
    (indep : ∀ e ∈ edges, keep e.1 = true → keep e.2 = false)
    (scale : Nat) :
    total vs (fun v => signed keep v (degree edges v * scale)) ≤ 0 := by
  induction edges with
  | nil =>
    have zero (v : V) : signed keep v (degree [] v * scale) = 0 := by simp [degree, signed]
    simp [zero, total]
    clear nd cover
    induction vs <;> simp_all
  | cons e es ih =>
    obtain ⟨x,y⟩ := e
    have h := indep (x,y) (by simp)
    specialize ih (fun e he => indep e (by simp [he]))
    let f v := signed keep v scale
    have expand : (fun v => signed keep v (degree ((x,y)::es) v * scale)) =
        (fun v => ((if v = x then f v else 0) + (if v = y then f v else 0)) +
          signed keep v (degree es v * scale)) := by
      funext v
      simp only [degree, Int.add_mul, f, signed]
      split <;> split <;> split <;> simp <;> omega
    rw [expand, plus, plus, point vs nd x f, point vs nd y f, if_pos (cover x), if_pos (cover y)]
    change keep x = true → keep y = false at h
    have pair : f x + f y ≤ 0 := by
      unfold f signed
      cases hx : keep x with
      | true => simp [h hx]; omega
      | false => cases keep y <;> simp <;> omega
    omega

def err (a b : Int) := max (a - b) (b - a)

theorem bound (vs : List V) (nd : vs.Nodup) (cover : ∀ v, v ∈ vs)
    (edges : List (V × V)) (keep : V → Bool)
    (indep : ∀ e ∈ edges, keep e.1 = true → keep e.2 = false)
    (scale : Nat) (center : Int) :
    (2 * ((vs.filter keep).length : Int) - vs.length) * center ≤
      total vs (fun v => err center (degree edges v * scale)) := by
  have inc := incidence vs nd cover edges keep indep scale
  suffices (2 * ((vs.filter keep).length : Int) - vs.length) * center ≤
      total vs (fun v => err center (degree edges v * scale)) +
      total vs (fun v => signed keep v (degree edges v * scale)) by omega
  clear inc nd cover
  induction vs with
  | nil => simp [total]
  | cons v vs ih =>
    cases hv : keep v <;>
      simp [hv, total, signed, err, Int.sub_mul, Int.add_mul, Int.mul_assoc] at * <;>
      omega

end MathematicalInvention.ProtectedLaws
