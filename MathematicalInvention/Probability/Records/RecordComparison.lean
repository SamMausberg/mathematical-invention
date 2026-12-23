import Std

/-! # 36.1 Marked inputs and 36.2 Simultaneous witnesses

https://github.com/SamMausberg/mathematical-invention/blob/main/tex/probability/records/record-comparison.tex#L19 · records:marks · Records.comparison_iff
https://github.com/SamMausberg/mathematical-invention/blob/main/tex/probability/records/record-comparison.tex#L37 · records:witnesses · Records.pointwise_iff

The cell at an input contains all states compatible with the visible
record. No disjointness or finiteness assumption is needed here.
-/

namespace MathematicalInvention.Records

variable {X : Type u} {P : Type v} {Q : Type w}

def Sub (s t : X → Prop) : Prop := ∀ x, s x → t x

/-- A task is given by the validity sets of the available actions. -/
def Served (task : (X → Prop) → Prop) (cell : X → Prop) : Prop :=
  ∃ action, task action ∧ Sub cell action

def Fails (task : (X → Prop) → Prop) (a : X → X → Prop) (x : X) : Prop :=
  ¬ Served task (a x)

def Hits (a b : X → X → Prop) (s : X → Prop) (x : X) : Prop :=
  ∃ y, s y ∧ Sub (a y) (b x)

/-- A mark must be able to fail without violating mandatory service. -/
def Admissible (required : (X → Prop) → Prop) (a : X → X → Prop) (s : X → Prop) : Prop :=
  ∀ y, s y → ∀ c, required c → ¬ Sub (a y) c

/-- The most permissive task failing at every marked input. -/
def Avoid (a : X → X → Prop) (s : X → Prop) (action : X → Prop) : Prop :=
  ∀ y, s y → ¬ Sub (a y) action

theorem fails_avoid_iff (a b : X → X → Prop) (s : X → Prop) (x : X) :
    Fails (Avoid a s) b x ↔ Hits a b s x := by
  constructor
  · intro fail
    apply Classical.byContradiction
    intro h
    exact fail ⟨b x, fun y hy sub => h ⟨y, hy, sub⟩, fun _ hx => hx⟩
  · rintro ⟨y, hy, sub⟩ ⟨u, hu, bx⟩
    exact hu y hy (fun z hz => bx z (sub z hz))

variable (a : P → X → X → Prop) (b : Q → X → X → Prop)
  (required : (X → Prop) → Prop)

/-- For instance, compare the mass of left failures with the mass of
right failures plus an allowed loss. -/
theorem comparison_iff (within : (X → Prop) → (X → Prop) → Prop)
    (mono : ∀ {s t s' t'}, Sub s' s → Sub t t' → within s t → within s' t') :
    (∀ task, (∀ c, required c → Served task c) →
      ∀ p, ∃ q, within (Fails task (a p)) (Fails task (b q))) ↔
    (∀ p s, Admissible required (a p) s →
      ∃ q, within s (Hits (a p) (b q) s)) := by
  constructor
  · intro all p s hs
    have legal : ∀ c, required c → Served (Avoid (a p) s) c :=
      fun c hc => ⟨c, fun y hy => hs y hy c hc, fun _ hx => hx⟩
    obtain ⟨q, hq⟩ := all _ legal p
    refine ⟨q, mono ?_ ?_ hq⟩
    · exact fun x hx => (fails_avoid_iff _ _ _ _).mpr ⟨x, hx, fun _ h => h⟩
    · exact fun x hx => (fails_avoid_iff _ _ _ _).mp hx
  · intro marks task legal p
    have hs : Admissible required (a p) (Fails task (a p)) := by
      intro y hy c hc sub
      obtain ⟨u, hu, cu⟩ := legal c hc
      exact hy ⟨u, hu, fun z hz => cu z (sub z hz)⟩
    obtain ⟨q, hq⟩ := marks p _ hs
    refine ⟨q, mono (fun _ h => h) ?_ hq⟩
    rintro x ⟨y, hy, sub⟩ ⟨u, hu, bx⟩
    exact hy ⟨u, hu, fun z hz => bx z (sub z hz)⟩

/-- Failure of pointwise coverage has one witness input per right procedure. -/
theorem pointwise_iff :
    (∀ p s, Admissible required (a p) s → ∃ q, Sub s (Hits (a p) (b q) s)) ↔
    ¬ ∃ (p : P) (x : Q → X),
      (∀ t c, required c → ¬ Sub (a p (x t)) c) ∧
      (∀ q t, ¬ Sub (a p (x t)) (b q (x q))) := by
  constructor
  · rintro ok ⟨p, x, legal, misses⟩
    have hs : Admissible required (a p) (fun y => ∃ t, x t = y) := by
      rintro _ ⟨t, rfl⟩
      exact legal t
    obtain ⟨q, hq⟩ := ok p _ hs
    obtain ⟨_, ⟨t, rfl⟩, sub⟩ := hq (x q) ⟨q, rfl⟩
    exact misses q t sub
  · intro no p s hs
    apply Classical.byContradiction
    intro h
    have miss (q : Q) : ∃ x, s x ∧ ¬ Hits (a p) (b q) s x := by
      apply Classical.byContradiction
      intro none
      exact h ⟨q, fun x hx => Classical.byContradiction fun bad => none ⟨x, hx, bad⟩⟩
    let x := fun q => Classical.choose (miss q)
    have spec (q : Q) : s (x q) ∧ ¬ Hits (a p) (b q) s (x q) :=
      Classical.choose_spec (miss q)
    exact no ⟨p, x, fun t => hs _ (spec t).1,
      fun q t sub => (spec q).2 ⟨x t, (spec t).1, sub⟩⟩

end MathematicalInvention.Records
