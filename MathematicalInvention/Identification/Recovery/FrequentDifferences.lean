import Std

/-!
# Differences with more than half the possible witnesses

A difference is a cancellative two-place observation. For ideal
names its allowed values have a matching on the whole palette.
128.5 Recovering the group in a quotient
https://github.com/SamMausberg/mathematical-invention/blob/main/tex/identification/recovery/one-edit.tex#L155 · edit:decoder · FrequentDifferences.recover
-/

namespace MathematicalInvention.FrequentDifferences

variable {X Y D : Type}

theorem splitCount (xs : List X) (p : X → Bool) :
    (xs.filter p).length + (xs.filter (fun x => !p x)).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : p x <;> simp [h] <;> omega

theorem mapped (xs : List X) (nd : xs.Nodup) (f : X → Y)
    (inj : Function.Injective f) : (xs.map f).Nodup :=
  List.pairwise_map.mpr (nd.imp fun ne eq => ne (inj eq))

theorem losses (xs : List X) (nd : xs.Nodup) (bad : List X) (f : X → X)
    (inj : Function.Injective f) :
    ∃ ys : List X, ys.Nodup ∧ (∀ x ∈ ys, x ∈ xs ∧ f x ∉ bad) ∧
      xs.length ≤ ys.length + bad.length := by
  classical
  let a := xs.filter (fun x => decide (f x ∈ bad))
  let b := xs.filter (fun x => !decide (f x ∈ bad))
  have ha : a.Nodup := nd.filter _
  have m : (a.map f).Nodup := mapped a ha f inj
  have bound := m.length_le_of_subset (l₂ := bad) (by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    exact of_decide_eq_true (List.mem_filter.mp hx).2)
  rw [List.length_map] at bound
  refine ⟨b, nd.filter _, ?_, ?_⟩
  · simp [b]
  · have eq : a.length + b.length = xs.length := splitCount _ _
    omega

def frequent (xs : List X) (R : X → X → Prop) : Prop :=
  ∃ ps : List (X × X), ps.Nodup ∧ xs.length < 2 * ps.length ∧
    ∀ p ∈ ps, R p.1 p.2

theorem recover (xs bad : List X) (nd : xs.Nodup)
    (small : 4 * bad.length < xs.length)
    (z ideal : X → Y) (inj : Function.Injective z)
    (good : ∀ x, x ∉ bad → z x = ideal x)
    (diff : Y → Y → D) (left : ∀ y, Function.Injective (diff y))
    (right : ∀ y, Function.Injective (fun x => diff x y))
    (allowed : D → Prop) (inside : ∀ x y, allowed (diff (ideal x) (ideal y)))
    (matchAll : ∀ d, allowed d → ∃ f : X → X, Function.Injective f ∧
      ∀ x, diff (ideal x) (ideal (f x)) = d) (d : D) :
    frequent xs (fun x y => diff (z x) (z y) = d) ↔ allowed d := by
  classical
  constructor
  · rintro ⟨ps,hp,big,ok⟩
    apply Classical.byContradiction
    intro no
    let a := ps.filter (fun p => decide (p.1 ∈ bad))
    let b := ps.filter (fun p => !decide (p.1 ∈ bad))
    have ha : (a.map Prod.fst).Nodup := by
      apply List.pairwise_map.mpr
      refine List.Pairwise.imp_of_mem ?_ (show a.Nodup from hp.filter _)
      intro p q h k ne eq
      have same := (ok p (List.mem_filter.mp h).1).trans (ok q (List.mem_filter.mp k).1).symm
      change p.1 = q.1 at eq
      rw [eq] at same
      exact ne (Prod.ext eq (inj (left _ same)))
    have hb : (b.map Prod.snd).Nodup := by
      apply List.pairwise_map.mpr
      refine List.Pairwise.imp_of_mem ?_ (show b.Nodup from hp.filter _)
      intro p q h k ne eq
      have same := (ok p (List.mem_filter.mp h).1).trans (ok q (List.mem_filter.mp k).1).symm
      change p.2 = q.2 at eq
      rw [eq] at same
      exact ne (Prod.ext (inj (right _ same)) eq)
    have ca := ha.length_le_of_subset (l₂ := bad) (by
      intro x hx
      obtain ⟨p,h,rfl⟩ := List.mem_map.mp hx
      exact of_decide_eq_true (List.mem_filter.mp h).2)
    have cb := hb.length_le_of_subset (l₂ := bad) (by
      intro x hx
      obtain ⟨p,h,rfl⟩ := List.mem_map.mp hx
      have out : p.1 ∉ bad := by simpa using (List.mem_filter.mp h).2
      apply Classical.byContradiction
      intro hn
      have eq := ok p (List.mem_filter.mp h).1
      change diff (z p.1) (z p.2) = d at eq
      rw [good _ out, good _ hn] at eq
      exact no (eq ▸ inside p.1 p.2))
    rw [List.length_map] at ca cb
    have eq : a.length + b.length = ps.length := splitCount _ _
    omega
  · intro hd
    obtain ⟨f,hf,eq⟩ := matchAll d hd
    obtain ⟨a,ha,ga,ca⟩ := losses xs nd bad id (fun _ _ h => h)
    obtain ⟨b,hb,gb,cb⟩ := losses a ha bad f hf
    refine ⟨b.map (fun x => (x,f x)), mapped b hb (fun x => (x,f x)) (fun _ _ h => congrArg Prod.fst h), ?_, ?_⟩
    · rw [List.length_map]; omega
    · intro p hp
      obtain ⟨x,h,rfl⟩ := List.mem_map.mp hp
      have out : x ∉ bad := (ga x (gb x h).1).2
      simp only [good x out, good _ (gb x h).2, eq x]

end MathematicalInvention.FrequentDifferences
