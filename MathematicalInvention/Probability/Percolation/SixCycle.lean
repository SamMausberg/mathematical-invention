import MathematicalInvention.Probability.Percolation.InclusionMoments

/-!
# Connectivity of the six-cycle

Bit i denotes closure of the edge from i to i+1 modulo six. The independence
test uses inclusion probabilities on every pair of vertex-disjoint supports.
Inclusion-exclusion gives the equivalent test on restriction laws.
43.2 Two paths
https://github.com/SamMausberg/mathematical-invention/blob/main/tex/probability/percolation/six-cycle.tex#L27 · cycle:paths · SixCycle.twoPaths
43.3 Adjacent pairs
https://github.com/SamMausberg/mathematical-invention/blob/main/tex/probability/percolation/six-cycle.tex#L42 · cycle:positive · SixCycle.positive
-/

namespace MathematicalInvention.SixCycle
open Std Lean.Grind
open MathematicalInvention.InclusionMoments

def ends (s : Nat) := s ||| ((2*s) % 64) ||| (s / 32)

def separate (s t : Nat) : Prop := ends s &&& ends t = 0
instance (s t : Nat) : Decidable (separate s t) := by unfold separate; infer_instance

def singles := [1, 2, 4, 8, 16, 32]
def adjacent := [3, 6, 12, 24, 48, 33]
def triples := [7, 14, 28, 56, 49, 35]

def count (ss : List Nat) (x : Nat) : Nat := (ss.map (hit · x)).sum
def connected (x : Nat) := if count singles x ≤ 1 then 1 else 0

/-- One three-edge path in units of 1/25. The product uses units of 1/625. -/
def paths : List (Nat × Nat) :=
  [(1,6), (2,9), (4,6), (5,4)]

def weight (s : Nat) : Nat :=
  (paths.map fun (i, a) =>
    (paths.map fun (j, b) => a*b*hit s (i+8*j)).sum).sum

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem twoPaths :
    weight 0 = 625 ∧
    (∀ s ∈ singles, 5 * weight s ≤ 2 * 625) ∧
    (∀ u ∈ paths, ∀ v ∈ paths, connected (u.1 + 8*v.1) = 0) ∧
    (∀ s : Fin 64, ∀ t : Fin 64, separate s t →
       625 * weight (s.val ||| t.val) = weight s * weight t) := by
  decide +kernel

/-- The mass functional of the two paths, before division by 625. -/
def mass (f : Nat → Nat) : Int :=
  Int.ofNat ((paths.map fun (i, a) =>
    (paths.map fun (j, b) => a*b*f (i+8*j)).sum).sum)

private theorem mass_add (f g : Nat → Nat) :
    mass (fun x => f x + g x) = mass f + mass g := by
  simp only [mass, paths, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Nat.mul_add, Int.ofNat_eq_natCast, Int.natCast_add]
  omega

/-- Independence for all specified patterns on separated restrictions.
L and M may be the downsets of any two vertex-disjoint edge sets. -/
theorem restrictions (L M : Nat → Prop)
    (left : ∀ i j, L i → L j → L (i ||| j))
    (right : ∀ i j, M i → M j → M (i ||| j))
    (disj : ∀ i j, L i → M j → i < 64 ∧ j < 64 ∧ separate i j)
    (s t : Nat) (hs : L s) (ht : M t)
    (a b : List Nat) (ha : ∀ i ∈ a, L i) (hb : ∀ i ∈ b, M i) :
    625 * mass (fun x => pattern s a x * pattern t b x) =
      mass (pattern s a) * mass (pattern t b) := by
  apply factor mass mass_add 625 L M left right _ s t hs ht a b ha hb
  intro i j li mj
  obtain ⟨bi, bj, sep⟩ := disj _ _ li mj
  have id := twoPaths.2.2.2 ⟨i, bi⟩ ⟨j, bj⟩ sep
  change 625 * Int.ofNat (weight (i ||| j)) = Int.ofNat (weight i) * Int.ofNat (weight j)
  have z := congrArg Int.ofNat id
  simp only [Int.ofNat_eq_natCast, Int.natCast_mul] at z
  exact z

variable {R : Type} [CommRing R] [LE R]

/-- Expectation of natural-valued functions on the 64 masks. -/
structure Law (R : Type) [CommRing R] [LE R] where
  E : (Nat → Nat) → R
  one : E (fun _ => 1) = 1
  add : ∀ f g, E (fun x => f x + g x) = E f + E g
  mono : ∀ f g, (∀ x : Fin 64, f x.val ≤ g x.val) → E f ≤ E g

namespace Law
attribute [local instance] Semiring.natCast
variable (P : Law R)

def m (s : Nat) := P.E (hit s)
def Independent : Prop :=
  ∀ s t : Nat, s < 64 → t < 64 → separate s t → P.m (s ||| t) = P.m s * P.m t

theorem zero : P.E (fun _ => 0) = 0 := by
  have h := P.add (fun _ => 0) (fun _ => 0)
  simp only [Nat.add_zero] at h
  grind

theorem times (n : Nat) (f : Nat → Nat) :
    P.E (fun x => n*f x) = (n : R)*P.E f := by
  induction n with
  | zero => simp only [Nat.zero_mul, P.zero]; grind
  | succ n ih =>
    simp only [Nat.succ_mul, P.add, ih]
    grind

theorem many (ss : List Nat) (a : R) (h : ∀ i ∈ ss, P.m i = a) :
    P.E (count ss) = (ss.length : R)*a := by
  induction ss with
  | nil => change P.E (fun _ => 0) = _; rw [P.zero]; simp only [List.length_nil]; grind
  | cons i ss ih =>
    have hi := h i (by simp)
    have hs := ih (fun j hj => h j (by simp [hj]))
    have he : count (i :: ss) = fun x => hit i x + count ss x := by
      funext x; simp [count]
    rw [he, P.add, hs, show P.E (hit i) = a from hi]
    simp only [List.length_cons]
    grind

theorem nonneg (f : Nat → Nat) : 0 ≤ P.E f := by
  rw [← P.zero]
  exact P.mono _ _ fun _ => Nat.zero_le _

end Law

def apart := [5, 9, 17, 10, 18, 34, 20, 36, 40]
def splitPair := [11, 19, 13, 37, 25, 41, 22, 38, 26, 50, 44, 52]
def alternating := [21, 42]
def splitTriple := [23, 46, 29, 58, 53, 43]
def opposite := [27, 45, 54]

/-- A decomposition into two separated edge sets for every pattern in a list. -/
def splits (patterns left right : List Nat) : Prop :=
  ∀ s ∈ patterns, ∃ i ∈ left, ∃ j ∈ right,
    i < 64 ∧ j < 64 ∧ separate i j ∧ i ||| j = s

instance (patterns left right : List Nat) : Decidable (splits patterns left right) := by
  unfold splits; infer_instance

theorem Law.products (P : Law R) (hi : P.Independent)
    {l r : List Nat} {a b : R} (hl : ∀ i ∈ l, P.m i = a)
    (hr : ∀ i ∈ r, P.m i = b) {ss : List Nat} (d : splits ss l r) :
    ∀ s ∈ ss, P.m s = a*b := by
  intro s hs
  obtain ⟨i, il, j, jr, bi, bj, sep, rfl⟩ := d s hs
  rw [hi i j bi bj sep, hl i il, hr j jr]

/-- Attach one separated edge to each triple. The triple probabilities
need not coincide. -/
theorem Law.attach (P : Law R) (hi : P.Independent)
    {q : R} (hs : ∀ i ∈ singles, P.m i = q)
    (ps : List (Nat × Nat))
    (ok : ∀ x ∈ ps, x.1 < 64 ∧ x.2 < 64 ∧ x.2 ∈ singles ∧ separate x.1 x.2) :
    P.E (count (ps.map fun x => x.1 ||| x.2)) =
      P.E (count (ps.map Prod.fst)) * q := by
  induction ps with
  | nil =>
    change P.E (fun _ => 0) = P.E (fun _ => 0) * q
    rw [P.zero]; grind
  | cons x ps ih =>
    obtain ⟨a,b,c,d⟩ := ok x (by simp)
    have tail := ih (fun y hy => ok y (by simp [hy]))
    have step (i : Nat) (s : List Nat) :
        P.E (count (i :: s)) = P.m i + P.E (count s) := by
      have : count (i :: s) = fun y => hit i y + count s y := by
        funext y; simp [count]
      rw [this, P.add]; rfl
    simp only [List.map_cons, step, tail]
    rw [hi _ _ a b d, hs _ c]
    grind

variable [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

private theorem impossible (q v t : R) (hq : 0 ≤ q) (h : 5*q ≤ 2) (ht : 0 ≤ t)
    (F : 4*(6*q) ≤ 2*(6*v + 9*(q*q)) + 6)
    (J : 2*(6*v + 9*(q*q)) + 6 ≤ 4*(6*q) + 12*(v*q))
    (L : 2*(6*q) + 6*(12*(v*q) + 2*(q*q*q)) + 2*t ≤
        4*(6*v + 9*(q*q)) + 5*(t*q) + 8*(3*(v*v))) : False := by
  have low : 0 ≤ 3*q - 1 - 2*v := by
    apply Classical.byContradiction
    intro hn
    have := OrderedRing.mul_pos (show 0 < 1-q by grind)
      (show 0 < 2*v+1-3*q by grind)
    grind
  have up : 25*(3*q - 1 - 2*v) ≤ 2 := by
    have := OrderedRing.mul_nonneg (show 0 ≤ 2-5*q by grind)
      (show 0 ≤ 1+15*q by grind)
    grind
  have sq := OrderedRing.mul_nonneg low (show 0 ≤ 2-25*(3*q-1-2*v) by grind)
  have qt := OrderedRing.mul_nonneg (show 0 ≤ 2-5*q by grind) ht
  have slope : 1 ≤ 125*(2*q*q*q + 3*q*q - 4*q + 1) := by
    have a := OrderedRing.mul_nonneg (show 0 ≤ 2-5*q by grind) (show 0 ≤ 2-5*q by grind)
    have b := OrderedRing.mul_nonneg a (show 0 ≤ 23+10*q by grind)
    grind
  grind

set_option maxHeartbeats 1600000 in
/-- Even equality of the one- and two-edge arc moments within
each length suffices. No symmetry of longer arcs is required. -/
theorem positive (P : Law R) (hi : P.Independent)
    (q v : R) (floor : 5*q ≤ 2)
    (hs : ∀ i ∈ singles, P.m i = q)
    (ha : ∀ i ∈ adjacent, P.m i = v) :
    0 < P.E connected := by
  have d := P.products hi hs hs (ss := apart) (by decide +kernel)
  have n := P.many singles q hs
  have a := P.many adjacent v ha
  have b := P.many splitPair _ (P.products hi ha hs (by decide +kernel))
  have e := P.many apart _ d
  have h := P.many alternating _ (P.products hi d hs (by decide +kernel))
  have g : P.E (count splitTriple) = P.E (count triples) * q :=
    P.attach hi hs [(7,16), (14,32), (28,1), (56,2), (49,4), (35,8)] (by decide)
  have z := P.many opposite _ (P.products hi ha ha (by decide +kernel))
  have F := P.mono
    (fun x => 4 * count singles x)
    (fun x => 2 * (count adjacent x + count apart x) + 6 * 1)
    (by decide +kernel)
  have J := P.mono
    (fun x => 2 * (count adjacent x + count apart x) + 6 * 1)
    (fun x => 4 * count singles x + count splitPair x + 6 * connected x)
    (by decide +kernel)
  have L := P.mono
    (fun x => 2 * count singles x +
      6 * (count splitPair x + count alternating x) + 2 * count triples x)
    (fun x => 4 * (count adjacent x + count apart x) +
      5 * count splitTriple x + 8 * count opposite x + 2 * connected x)
    (by decide +kernel)
  have q0 : 0 ≤ q := (hs 1 (by decide)) ▸ P.nonneg (hit 1)
  have t0 := P.nonneg (count triples)
  simp only [P.add, P.times, P.one, n, a, e, b, h, g, z] at F J L
  simp only [singles, adjacent, apart, splitPair, alternating,
    opposite, List.length_cons, List.length_nil, Nat.reduceAdd] at F J L
  apply Classical.byContradiction
  intro hz
  apply impossible q v (P.E (count triples)) q0 floor <;> grind

end MathematicalInvention.SixCycle
