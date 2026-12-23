import Std

/-!
# Left invariant Latin partitions and their normal subgroups
245.2 Invariant Latin partitions
https://github.com/SamMausberg/mathematical-invention/blob/main/tex/reversible/transfer/latin-partitions.tex#L54 · transfer:graph · LatinGraph.graph
-/

namespace MathematicalInvention.LatinGraph

structure Law (A : Type) where
  e : A
  m : A → A → A
  i : A → A
  unitL : ∀ x, m e x = x
  unitR : ∀ x, m x e = x
  invL : ∀ x, m (i x) x = e
  invR : ∀ x, m x (i x) = e
  assoc : ∀ x y z, m (m x y) z = m x (m y z)

variable {A B S : Type}
variable (G : Law A) (H : Law B)

theorem cancel (u v w : A) : G.m u v = G.m u w ↔ v = w := by
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  have t := congrArg (G.m (G.i u)) h
  rwa [← G.assoc, ← G.assoc, G.invL, G.unitL, G.unitL] at t

theorem divide (a b c : A) : G.m a (G.i b) = c ↔ a = G.m c b := by
  constructor
  · intro h
    rw [← h, G.assoc, G.invL, G.unitR]
  · intro h
    rw [h, G.assoc, G.invR, G.unitR]

structure Latin (M : A → B → S) : Prop where
  row : ∀ x y z, M x y = M x z → y = z
  col : ∀ y x z, M x y = M z y → x = z
  rows : ∀ x s, ∃ y, M x y = s
  cols : ∀ y s, ∃ x, M x y = s

def Left (M : A → B → S) : Prop :=
  ∀ u v x y z w, M x y = M z w → M (G.m u x) (H.m v y) = M (G.m u z) (H.m v w)

def Right (M : A → B → S) : Prop :=
  ∀ u v x y z w, M x y = M z w → M (G.m x u) (H.m y v) = M (G.m z u) (H.m w v)

structure Iso (p : A → B) : Prop where
  inj : ∀ x z, p x = p z → x = z
  onto : ∀ y, ∃ x, p x = y
  prod : ∀ x z, p (G.m x z) = H.m (p x) (p z)

def code (p : A → B) (x : A) (y : B) := H.m y (H.i (p x))

theorem graph {M : A → B → S} (l : Latin M) (h : Left G H M) :
    ∃ p, Iso G H p ∧ (∀ x y, M x y = M G.e H.e ↔ y = p x) ∧
      ∀ x y z w, M x y = M z w ↔ code H p x y = code H p z w := by
  let p x := Classical.choose (l.rows x (M G.e H.e))
  have hp (x) : M x (p x) = M G.e H.e := Classical.choose_spec (l.rows x _)
  have mem (x y) : M x y = M G.e H.e ↔ y = p x :=
    ⟨fun e => l.row _ _ _ (e.trans (hp x).symm), fun e => e.symm ▸ hp x⟩
  refine ⟨p, ⟨?_, ?_, ?_⟩, mem, ?_⟩
  · intro x z eq
    apply l.col (p z)
    rw [← eq, hp, eq, hp]
  · intro y
    obtain ⟨x, e⟩ := l.cols y (M G.e H.e)
    exact ⟨x, ((mem x y).mp e).symm⟩
  · intro x z
    apply Eq.symm
    apply (mem _ _).mp
    have t := h x (p x) _ _ _ _ (hp z)
    rwa [G.unitR, H.unitR, hp] at t
  · have norm (x y) : M x y = M G.e (code H p x y) := by
      have t := h G.e (code H p x y) _ _ _ _ (hp x)
      have f : H.m (code H p x y) (p x) = y := ((divide H y (p x) _).mp rfl).symm
      rwa [G.unitL, G.unitL, H.unitR, f] at t
    intro x y z w
    rw [norm x y, norm z w]
    exact ⟨l.row _ _ _, congrArg (M G.e)⟩

theorem commutative {M : A → B → S} (l : Latin M) (h : Left G H M)
    (r : Right G H M) : ∀ x z, G.m x z = G.m z x := by
  obtain ⟨p, _, mem, _⟩ := graph G H l h
  intro x z
  have t := (mem x (p x)).mpr rfl
  have a := r z H.e _ _ _ _ t
  have b := h z H.e _ _ _ _ t
  rw [H.unitR, G.unitL, H.unitR] at a
  rw [H.unitL, G.unitR, H.unitL] at b
  exact l.col _ _ _ (a.trans b.symm)

theorem converse {p : A → B} (s : Iso G H p) :
    Latin (code H p) ∧ Left G H (code H p) ∧
      (Right G H (code H p) ↔ ∀ x z, G.m x z = G.m z x) := by
  have norm (x y) : H.m (code H p x y) (p x) = y :=
    ((divide H y (p x) _).mp rfl).symm
  have latin : Latin (code H p) := by
    constructor
    · intro x y z eq
      rw [← norm x y, eq, norm]
    · intro y x z eq
      apply s.inj
      apply (cancel H (code H p z y) _ _).mp
      rw [norm, ← eq, norm]
    · intro x y
      exact ⟨H.m y (p x), (divide H _ _ _).mpr rfl⟩
    · intro y t
      obtain ⟨x, e⟩ := s.onto (H.m (H.i t) y)
      refine ⟨x, (divide H _ _ _).mpr ?_⟩
      rw [e, ← H.assoc, H.invR, H.unitL]
  have left : Left G H (code H p) := by
    have action (u v x y) : code H p (G.m u x) (H.m v y) =
        H.m (H.m v (code H p x y)) (H.i (p u)) := by
      apply (divide H _ _ _).mpr
      rw [s.prod, ← H.assoc, H.assoc _ (H.i _), H.invL, H.unitR, H.assoc, norm]
    intro u v x y z w eq
    rw [action, action u v z w, eq]
  refine ⟨latin, left, commutative G H latin left, ?_⟩
  intro ab u v x y z w eq
  have ab' (a b) : H.m a b = H.m b a := by
    obtain ⟨i, rfl⟩ := s.onto a
    obtain ⟨j, rfl⟩ := s.onto b
    rw [← s.prod, ← s.prod, ab]
  rw [ab x u, ab z u, ab' y v, ab' w v]
  exact left u v x y z w eq

end MathematicalInvention.LatinGraph
