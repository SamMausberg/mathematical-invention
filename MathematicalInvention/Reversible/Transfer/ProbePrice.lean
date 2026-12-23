import Std

/-!
# Transcript lower bounds for conversion
245.1 Two possible prices
https://github.com/SamMausberg/mathematical-invention/blob/main/tex/reversible/transfer/latin-partitions.tex#L10 · transfer:price · ProbePrice.priceLower
-/

namespace MathematicalInvention.ProbePrice

variable {W A S T : Type}

inductive Reader (Q A T : Type) where
  | done : T → Reader Q A T
  | ask : Q → (A → Reader Q A T) → Reader Q A T

variable {Q : Type}

def run (w : Q → A) : Reader Q A T → List Q × T
  | .done t => ([], t)
  | .ask q k => let r := run w (k (w q)); (q :: r.1, r.2)

theorem replay (w v : Q → A) (r : Reader Q A T)
    (same : ∀ q ∈ (run w r).1, w q = v q) : run w r = run v r := by
  induction r with
  | done => rfl
  | ask q k ih =>
    have h := same q (by simp [run])
    have e := ih (w q) (fun a ha => same a (List.mem_cons_of_mem q ha))
    simp only [run, ← h, e]

variable (source : (Q → A) → S) (target : (Q → A) → T)
    (read : S → Reader Q A T)

def Correct := ∀ w, (run w (read (source w))).2 = target w

theorem certificate (ok : Correct source target read) (w v : Q → A)
    (e : source w = source v)
    (same : ∀ q ∈ (run w (read (source w))).1, w q = v q) :
    target w = target v := by
  rw [← ok w, ← ok v, replay _ _ _ same, e]

theorem mandatory (ok : Correct source target read) (w : Q → A) (i : Q)
    (flip : ∃ v, source w = source v ∧ target w ≠ target v ∧ ∀ j, j ≠ i → w j = v j) :
    i ∈ (run w (read (source w))).1 := by
  obtain ⟨v, s, t, h⟩ := flip
  apply Classical.byContradiction
  intro absent
  exact t (certificate source target read ok w v s (fun q mem => h q (by
    intro eq
    exact absent (eq ▸ mem))))

theorem subsetSize (l xs : List Q) (distinct : l.Nodup)
    (cover : ∀ i ∈ l, i ∈ xs) : l.length ≤ xs.length := by
  classical
  induction l generalizing xs with
  | nil => simp
  | cons x l ih =>
    obtain ⟨a,b⟩ := List.nodup_cons.mp distinct
    have mem := cover x (by simp)
    have h := ih (xs.erase x) b (fun i hi =>
      (List.mem_erase_of_ne (by intro e; exact a (e ▸ hi) : i ≠ x)).mpr
        (cover i (by simp [hi])))
    have pos := List.length_pos_of_mem mem
    rw [List.length_erase_of_mem mem] at h
    simp only [List.length_cons]
    omega

/-- A pair of different targets in one source class, each realizable on any
short common transcript. The transcript may even be taken from a real input. -/
theorem priceLower (ok : Correct source target read) (w : Q → A)
    (common : Q → Bool) (d l : Nat)
    (moved : List Q) (distinct : moved.Nodup) (size : moved.length = d)
    (mismatch : ∀ i ∈ moved, common i = false ∧
        ∃ v, source w = source v ∧ target w ≠ target v ∧ ∀ j, j ≠ i → w j = v j)
    (a b : T) (ne : a ≠ b)
    (complete : ∀ L : List Q, (L.filter common).length < l → ∀ t, t = a ∨ t = b →
      ∃ v, source w = source v ∧ target v = t ∧ ∀ q ∈ L, w q = v q) :
    d + l ≤ (run w (read (source w))).1.length := by
  let L := (run w (read (source w))).1
  have q : moved.length ≤ (L.filter (fun i => !common i)).length := by
    apply subsetSize _ _ distinct
    intro i hi
    obtain ⟨hc,hv⟩ := mismatch i hi
    exact List.mem_filter.mpr ⟨mandatory source target read ok w i hv, by simp [hc]⟩
  have total (xs : List Q) :
      (xs.filter common).length + (xs.filter (fun i => !common i)).length = xs.length := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      cases hx : common x <;> simp [List.filter, hx] <;> omega
  suffices l ≤ (L.filter common).length by
    change d + l ≤ L.length
    have s := total L
    omega
  apply Classical.byContradiction
  intro low
  have r := complete L (by omega)
  have uniq (t : T) (ht : t = a ∨ t = b) : target w = t := by
    obtain ⟨v, he, hv, matchOn⟩ := r t ht
    exact (certificate source target read ok w v he matchOn).trans hv
  exact ne ((uniq a (.inl rfl)).symm.trans (uniq b (.inr rfl)))

theorem prices (d l p : Nat) (agree : Prop) [Decidable agree] (need : d ≤ p)
    (route : p ≤ d + l) (rename : agree → p ≤ d) (hard : ¬agree → d + l ≤ p) :
    p = if agree then d else d + l := by
  split
  · exact Nat.le_antisymm (rename ‹_›) need
  · exact Nat.le_antisymm route (hard ‹_›)

end MathematicalInvention.ProbePrice
