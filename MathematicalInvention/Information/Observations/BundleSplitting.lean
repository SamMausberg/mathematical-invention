import Std

/-!
# Splitting a joint observation over powers of ℤ/4

The row hypotheses describe the fibres after the entropy reduction.
No probability or entropy assumptions are formalized here.
11.10 Coordinate tests
https://github.com/SamMausberg/mathematical-invention/blob/main/tex/information/observations/bundle-splitting.tex#L106 · retract:coordinates · Bundle.coordinate_iff
-/

namespace MathematicalInvention.Bundle

structure World (ι : Type) where
  a : ι → Fin 4
  b : ι → Fin 4
  c : ι → Fin 4

variable {ι L : Type}

def twice (a : ι → Fin 4) := fun i => 2 * a i
def e (x : World ι) := fun i => x.a i + x.c i
def u (x : World ι) := fun i => e x i + twice x.b i
def key (x : World ι) := (twice x.a, u x)

/-- Fixed labels determine two cosets. Within one label E and twice B
determine each other. Each label meets every B column. -/
structure Rows (r : World ι → L) : Prop where
  blocks : ∀ x y, r x = r y → twice x.a = twice y.a ∧ twice x.c = twice y.c
  bijection : ∀ x y, r x = r y → (e x = e y ↔ twice x.b = twice y.b)
  full : ∀ x b, ∃ y, r x = r y ∧ y.b = b
  cell : ∀ x y, twice x.a = twice y.a → twice x.c = twice y.c →
    e x = e y → twice x.b = twice y.b → r x = r y

def Respects (r : World ι → L) (f : World ι → World ι) :=
  ∀ x y, r x = r y → r (f x) = r (f y)

def Split (r : World ι → L) :=
  ∀ x y, r x = r y ↔ key x = key y

variable [DecidableEq ι]

def keep (i : ι) (v : ι → Fin 4) := fun j => if j = i then v j else 0
def project (i : ι) (x : World ι) : World ι :=
  ⟨keep i x.a, keep i x.b, keep i x.c⟩

private theorem single (i : ι) (f g : ι → Fin 4) :
    keep i f = keep i g ↔ f i = g i := by
  constructor
  · intro h; simpa [keep] using congrFun h i
  · intro h; funext j; by_cases hj : j = i <;> simp [keep, hj, h]

private theorem projE (i : ι) (x : World ι) :
    e (project i x) = keep i (e x) := by
  funext j; by_cases h : j = i <;> simp [e, project, keep, h]

private theorem projTwice (i : ι) (a : ι → Fin 4) :
    twice (keep i a) = keep i (twice a) := by
  funext j; by_cases h : j = i <;> simp [twice, keep, h]

private theorem projU (i : ι) (x : World ι) :
    u (project i x) = keep i (u x) := by
  funext j; by_cases h : j = i <;> simp [u, e, twice, project, keep, h]

private theorem bit :
    ∀ s t b d : Fin 4, 2*s = 2*t → (s = t ↔ 2*b = 2*d) →
      s + 2*b = t + 2*d := by decide +kernel

private theorem parity :
    ∀ a b c : Fin 4, 2*(a+c+2*b) = 2*a + 2*c := by decide +kernel

private theorem cancel :
    ∀ a b c d : Fin 4, a = b → a+c = b+d → c = d := by decide +kernel

theorem detect {r : World ι → L} (rows : Rows r)
    (ok : ∀ i, Respects r (project i)) (x y : World ι) (h : r x = r y) :
    u x = u y := by
  funext i
  have ht := rows.bijection _ _ (ok i x y h)
  change e (project i x) = e (project i y) ↔ twice (keep i x.b) = twice (keep i y.b) at ht
  rw [projE, projE, projTwice, projTwice, single, single] at ht
  apply bit _ _ _ _ _ ht
  have ha := congrFun (rows.blocks x y h).1 i
  have hc := congrFun (rows.blocks x y h).2 i
  have dist : ∀ a c : Fin 4, 2*(a+c) = 2*a + 2*c := by decide
  simp only [twice] at ha hc
  simp only [e, dist, ha, hc]

theorem coordinate_iff {r : World ι → L} (rows : Rows r) :
    (∀ i, Respects r (project i)) ↔ Split r := by
  constructor
  · intro ok x y
    have forward : ∀ x y, r x = r y → key x = key y :=
      fun x y h => Prod.ext (rows.blocks x y h).1 (detect rows ok x y h)
    refine ⟨forward x y, ?_⟩
    intro he
    obtain ⟨z, hxz, hb⟩ := rows.full x y.b
    have hz := (forward x z hxz).symm.trans he
    have ha : twice z.a = twice y.a := congrArg Prod.fst hz
    have hu : u z = u y := congrArg Prod.snd hz
    have hc : twice z.c = twice y.c := by
      funext i
      have hp := congrArg (fun t : Fin 4 => 2*t) (congrFun hu i)
      simp only [u, e, twice, parity] at hp
      exact cancel _ _ _ _ (congrFun ha i) hp
    have he' : e z = e y := by
      funext i
      have eq := congrFun hu i
      simp only [u, hb] at eq
      exact (show ∀ s t a : Fin 4, s+a = t+a → s = t by decide) _ _ _ eq
    exact hxz.trans (rows.cell _ _ ha hc he' (congrArg twice hb))
  · intro split i x y h
    have eq := (split x y).mp h
    have ha : twice x.a = twice y.a := congrArg Prod.fst eq
    have hu : u x = u y := congrArg Prod.snd eq
    apply (split _ _).mpr
    change (twice (keep i x.a), u (project i x)) = (twice (keep i y.a), u (project i y))
    rw [projTwice, projTwice, projU, projU, ha, hu]

end MathematicalInvention.Bundle
