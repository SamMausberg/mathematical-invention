import Std

/-!
# Union tests for finite packet sets

A point belongs to the closure if no extension can detect its insertion.
147.1 Observable closure
https://github.com/SamMausberg/mathematical-invention/blob/main/tex/continuations/second-deck.tex#L34 · packet:closure · Boundary.observable
-/
namespace MathematicalInvention.Boundary

variable {J : Type}
abbrev PacketSet (J : Type) := J → Prop

def join (a b : PacketSet J) : PacketSet J := fun j => a j ∨ b j

def same (h : PacketSet J → Bool) (a b : PacketSet J) :=
  ∀ c, h (join a c) = h (join b c)

def closure (h : PacketSet J → Bool) (a : PacketSet J) : PacketSet J :=
  fun j => ∀ t : PacketSet J, (∀ i, a i → t i) →
    h t = h (fun i => t i ∨ i = j)

theorem extensivity (h : PacketSet J → Bool) (a : PacketSet J) (j : J) (hj : a j) :
    closure h a j := by
  intro t sub
  apply congrArg h
  funext i
  exact propext ⟨Or.inl, fun q => q.elim id (fun eq => eq.symm ▸ sub j hj)⟩

theorem transfer (h : PacketSet J → Bool) (a b : PacketSet J)
    (e : same h a b) (j : J) (ha : closure h a j) : closure h b j := by
  intro t sub
  let u : PacketSet J := fun i => t i ∨ i = j
  have ht : join b t = t := by
    funext i
    exact propext ⟨fun q => q.elim (sub i) id, Or.inr⟩
  have hu : join b u = u := by
    funext i
    exact propext ⟨fun q => q.elim (fun x => Or.inl (sub i x)) id, Or.inr⟩
  have ins : (fun i => join a t i ∨ i = j) = join a u := by
    funext i
    exact propext or_assoc
  change h t = h u
  calc
    _ = h (join b t) := congrArg h ht.symm
    _ = h (join a t) := (e t).symm
    _ = h (join a u) := ins ▸ ha (join a t) (fun _ => Or.inl)
    _ = h (join b u) := e u
    _ = h u := congrArg h hu

theorem fill (h : PacketSet J → Bool) (a t b : PacketSet J)
    (sub : ∀ i, a i → t i) (ok : ∀ i, b i → closure h a i)
    (xs : List J) (cover : ∀ i, b i → i ∈ xs) : h t = h (join t b) := by
  classical
  induction xs generalizing t b with
  | nil =>
    apply congrArg h
    funext i
    exact propext ⟨Or.inl, fun q => q.elim id (fun hb => by simpa using cover i hb)⟩
  | cons j xs ih =>
    let c : PacketSet J := fun i => b i ∧ i ≠ j
    have hc : ∀ i, c i → i ∈ xs :=
      fun i hi => (List.mem_cons.mp (cover i hi.1)).resolve_left hi.2
    have h1 := ih t c sub (fun i hi => ok i hi.1) hc
    by_cases hj : b j
    · have h2 := ok j hj (join t c) (fun i x => Or.inl (sub i x))
      refine h1.trans (h2.trans (congrArg h ?_))
      funext i
      simp only [join, c]
      by_cases eq : i = j
      · simp [eq, hj]
      · simp [eq]
    · refine h1.trans (congrArg h ?_)
      funext i
      by_cases eq : i = j
      · simp [join, c, eq, hj]
      · simp [join, c, eq]

theorem observable (all : List J) (covers : ∀ j, j ∈ all)
    (h : PacketSet J → Bool) (a b : PacketSet J) :
    same h a b ↔ closure h a = closure h b := by
  constructor
  · intro e
    funext i
    exact propext ⟨transfer h a b e i, transfer h b a (fun c => (e c).symm) i⟩
  · intro eq c
    have ab := fill h a (join a c) b (fun _ => Or.inl)
      (by rw [eq]; exact extensivity h b) all (fun j _ => covers j)
    have ba := fill h b (join b c) a (fun _ => Or.inl)
      (by rw [← eq]; exact extensivity h a) all (fun j _ => covers j)
    refine ab.trans (Eq.trans (congrArg h ?_) ba.symm)
    funext i
    simp only [join]
    exact propext (by constructor <;> intro p <;> rcases p with (p|p)|p <;> simp [p])

theorem compose (h : PacketSet J → Bool) (a b x y : PacketSet J)
    (left : same h a b) (right : same h x y) :
    same h (join a x) (join b y) := by
  intro c
  have perm (s t : PacketSet J) : join s (join t c) = join t (join s c) := by
    funext i
    exact propext (by simp only [join]; exact or_left_comm)
  have assoc (s t : PacketSet J) : join (join s t) c = join s (join t c) := by
    funext i
    exact propext or_assoc
  rw [assoc, assoc, left, perm b x, right, perm y b]

end MathematicalInvention.Boundary
