import MathematicalInvention.Circuits.Prediction.FixedMessages

/-!
# Synchronizing conditional readings on three successive wires

Each setting supplies full representatives on the first wire. Two
segments translate by all residues and preserve fullness. Below twice
the number of residues the middle wire admits a single labeling and
one family of representatives valid simultaneously at every setting.
102.1 Common representatives
https://github.com/SamMausberg/mathematical-invention/blob/main/tex/circuits/addition/state-removal.tex#L20 · width:shared · SharedLabels.synchronize
-/

namespace MathematicalInvention.SharedLabels

open MatchingTables FixedMessages

variable {m w : Nat} {Z : Type} {o : Fin m} {add : Fin m → Fin m → Fin m}

private theorem distinct {A B : Type} (f : A → B) (hf : Function.Injective f)
    (l : List A) (hl : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a l ih =>
    obtain ⟨ha, ht⟩ := List.nodup_cons.mp hl
    refine List.nodup_cons.mpr ⟨?_, ih ht⟩
    intro e
    obtain ⟨b, hb, eq⟩ := List.mem_map.mp e
    exact ha ((hf eq) ▸ hb)

theorem meet (small : w < 2 * m) (f g : Fin m → Fin w)
    (hf : Function.Injective f) (hg : Function.Injective g) : ∃ i j, f i = g j := by
  apply Classical.byContradiction
  intro dis
  have nd : ((List.finRange m).map f ++ (List.finRange m).map g).Nodup := by
    refine List.nodup_append.mpr ⟨distinct f hf _ (List.nodup_finRange m),
      distinct g hg _ (List.nodup_finRange m), ?_⟩
    intro a ha b hb eq
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hb
    exact dis ⟨i, j, eq⟩
  have n := nd.length_le_of_subset (l₂ := List.finRange w) (fun {x} _ => List.mem_finRange x)
  simp only [List.length_append, List.length_map, List.length_finRange] at n
  omega

structure Wire (Z : Type) (m w : Nat) where
  has : Z → Fin w → Prop
  full : Z → Fin w → Prop
  val : Z → Fin w → Fin m
  use : ∀ {z a}, full z a → has z a

structure Segment (add : Fin m → Fin m → Fin m) (P R : Wire Z m w) where
  push : Fin w → Fin m → Fin w
  valid : ∀ {z a}, P.has z a → ∀ t, R.has z (push a t)
  extendsFull : ∀ {z a}, P.full z a → ∀ t, R.full z (push a t)
  score : ∀ {z a}, P.has z a → ∀ t, R.val z (push a t) = add (P.val z a) t

variable {P R T : Wire Z m w}

private theorem erase (h : BooleanLaw o add) (x y t : Fin m) :
    add (add x t) (add y t) = add x y := by
  rw [h.assoc, h.comm y t, cancel h]

theorem Segment.injective (s : Segment add P R) (h : BooleanLaw o add)
    {i a} (ha : P.has i a) : Function.Injective (s.push a) := by
  intro x y eq
  have e := congrArg (R.val i) eq
  rw [s.score ha, s.score ha] at e
  rw [← cancel h (P.val i a) x, e, cancel h]

theorem difference (h : BooleanLaw o add) (small : w < 2 * m)
    (s : Segment add R T) {i j a b}
    (ia : R.has i a) (ja : R.has j a) (ib : R.has i b) (jb : R.has j b) :
    add (R.val i a) (R.val j a) = add (R.val i b) (R.val j b) := by
  obtain ⟨x, y, eq⟩ := meet small _ _ (s.injective h ia) (s.injective h ib)
  rw [← erase h _ _ x, ← s.score ia, ← s.score ja, eq,
      s.score ib, s.score jb, erase h]

def Complete (P : Wire Z m w) := ∀ i v, ∃ a, P.full i a ∧ P.val i a = v

private theorem pick (P : Wire Z m w) (rich : Complete P) (i : Z) :
    ∃ f : Fin m → Fin w, Function.Injective f ∧ ∀ x, P.full i (f x) := by
  let f := fun x => Classical.choose (rich i x)
  have e (x) : P.full i (f x) ∧ P.val i (f x) = x := Classical.choose_spec (rich i x)
  refine ⟨f, ?_, fun x => (e x).1⟩
  intro x y eq
  exact (e x).2.symm.trans ((congrArg (P.val i) eq).trans (e y).2)

theorem triple (h : BooleanLaw o add) (small : w < 2 * m) (s : Segment add P R)
    (rich : Complete P) (i j k : Z) :
    ∃ a, R.full i a ∧ R.full j a ∧ R.full k a := by
  have pair (z : Z) : ∃ a, P.full z a ∧ P.full k a := by
    obtain ⟨f, hf, pf⟩ := pick P rich z
    obtain ⟨g, hg, pg⟩ := pick P rich k
    obtain ⟨x, y, eq⟩ := meet small _ _ hf hg
    exact ⟨f x, pf x, eq.symm ▸ pg y⟩
  obtain ⟨a, ia, ka⟩ := pair i
  obtain ⟨b, jb, _⟩ := pair j
  obtain ⟨x, y, eq⟩ := meet small _ _ (s.injective h (P.use ia)) (s.injective h (P.use jb))
  exact ⟨_, s.extendsFull ia x, eq.symm ▸ s.extendsFull jb y, s.extendsFull ka x⟩

def Consistent (P : Wire Z m w) (add : Fin m → Fin m → Fin m) (δ : Z → Fin m) :=
  ∀ {i j a}, P.has i a → P.has j a → add (P.val i a) (δ i) = add (P.val j a) (δ j)

theorem offsets (h : BooleanLaw o add) (small : w < 2 * m) (s : Segment add P R)
    (t : Segment add R T) (rich : Complete P) (k : Z) :
    ∃ δ, Consistent R add δ := by
  have common (i) : ∃ a, R.has i a ∧ R.has k a := by
    obtain ⟨a, ia, _, ka⟩ := triple h small s rich i i k
    exact ⟨a, R.use ia, R.use ka⟩
  let b := fun i => Classical.choose (common i)
  let δ := fun i => add (R.val i (b i)) (R.val k (b i))
  have ref {i a} (ia : R.has i a) (ka : R.has k a) :
      add (R.val i a) (δ i) = R.val k a := by
    have e : R.has i (b i) ∧ R.has k (b i) := Classical.choose_spec (common i)
    unfold δ
    rw [difference h small t e.1 e.2 ia ka, cancel h]
  refine ⟨δ, ?_⟩
  intro i j a ia ja
  obtain ⟨c, ic, jc, kc⟩ := triple h small s rich i j k
  have eq := difference h small t ia ja (R.use ic) (R.use jc)
  have link : R.val i a = add (R.val j a) (add (R.val i c) (R.val j c)) := by
    rw [← eq, h.comm (R.val i a), cancel h]
  rw [link, h.assoc, h.comm (R.val i c), h.assoc, ref (R.use ic) (R.use kc),
      ← ref (R.use jc) (R.use kc), cancel h]

theorem pullback (h : BooleanLaw o add) (s : Segment add P R) {δ}
    (compatible : Consistent R add δ) : Consistent P add δ := by
  intro i j a ia ja
  have e := compatible (s.valid ia o) (s.valid ja o)
  rw [s.score ia, s.score ja, h.unit, h.unit] at e
  exact e

private theorem representatives (h : BooleanLaw o add) {δ : Z → Fin m}
    (rich : Complete P) (settings : Fin m → Z) :
    ∃ f : Fin m → Fin w, ∀ x, P.full (settings x) (f x) ∧
      add (P.val (settings x) (f x)) (δ (settings x)) = x := by
  have e (x) := rich (settings x) (add (δ (settings x)) x)
  refine ⟨fun x => Classical.choose (e x), fun x => ?_⟩
  obtain ⟨p, q⟩ := Classical.choose_spec (e x)
  exact ⟨p, by rw [q, h.comm, cancel h]⟩

theorem universal (h : BooleanLaw o add) (small : w < 2 * m) {δ}
    (compatible : Consistent P add δ) (rich : Complete P) (k : Z) :
    ∃ a, ∀ i, P.full i a := by
  obtain ⟨f, pf⟩ := representatives h (δ := δ) rich (fun _ => k)
  apply Classical.byContradiction
  intro none
  have missing (x) : ∃ i, ¬P.full i (f x) := Classical.not_forall.mp (fun e => none ⟨f x, e⟩)
  let z := fun x => Classical.choose (missing x)
  obtain ⟨g, pg⟩ := representatives h (δ := δ) rich z
  have uniq {i j a b x y} (p : P.full i a ∧ add (P.val i a) (δ i) = x)
      (q : P.full j b ∧ add (P.val j b) (δ j) = y) (eq : a = b) : x = y := by
    subst b
    exact p.2.symm.trans ((compatible (P.use p.1) (P.use q.1)).trans q.2)
  obtain ⟨x, y, eq⟩ := meet small f g (fun {a b} => uniq (pf a) (pf b))
    (fun {a b} => uniq (pg a) (pg b))
  have e := uniq (pf x) (pg y) eq
  subst y
  have absent : ¬P.full (z x) (f x) := Classical.choose_spec (missing x)
  rw [eq] at absent
  exact absent (pg x).1

theorem synchronize (h : BooleanLaw o add) (small : w < 2 * m) (s : Segment add P R)
    (t : Segment add R T) (rich : Complete P) (k : Z) :
    ∃ δ : Z → Fin m, Consistent P add δ ∧ Consistent R add δ ∧
      ∃ f : Fin m → Fin w, Function.Injective f ∧
        ∀ x i, R.full i (f x) ∧ add (R.val i (f x)) (δ i) = x := by
  obtain ⟨δ, cr⟩ := offsets h small s t rich k
  have cp : Consistent P add δ := pullback h s cr
  obtain ⟨a, all⟩ := universal h small cp rich k
  let u := add (P.val k a) (δ k)
  let f := fun x => s.push a (add u x)
  have e (x i) : R.full i (f x) ∧ add (R.val i (f x)) (δ i) = x := by
    refine ⟨s.extendsFull (all i) _, ?_⟩
    unfold f
    rw [s.score (P.use (all i)), h.assoc, h.comm (add u x), ← h.assoc,
        cp (P.use (all i)) (P.use (all k))]
    exact cancel h u x
  refine ⟨δ, cp, cr, f, ?_, e⟩
  intro x y eq
  exact (e x k).2.symm.trans ((congrArg (fun b => add (R.val k b) (δ k)) eq).trans (e y k).2)

end MathematicalInvention.SharedLabels
