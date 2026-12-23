import Std

/-!
# Query accounting with deferred translations

A stage has one closing advance beyond the new positions.
Each retiring pair saves one distinct start. When no new
pair is stored there is one additional free start.
138.3 Deferred translations
https://github.com/SamMausberg/mathematical-invention/blob/main/tex/identification/recovery/adaptive-translations.tex#L54 · learn:defer · DeferredPairs.budget
-/
namespace MathematicalInvention.DeferredPairs

structure Stage where
  starts : List Nat
  paid : Nat → Bool
  retired : List Nat
  distinct : retired.Nodup
  skipped : ∀ i ∈ retired, i ∈ starts ∧ paid i = false
  stored : Nat
  single : stored ≤ 1
  free : stored = 0 → ∃ i ∈ starts, paid i = false ∧ i ∉ retired
  growth : Nat
  size : starts.length = growth + 1

def cost (s : Stage) := (s.starts.filter s.paid).length

theorem saving (s : Stage) : cost s + s.retired.length ≤ s.growth + s.stored := by
  let unused := s.starts.filter (fun i => !s.paid i)
  have mem {i} (h : i ∈ s.starts) (p : s.paid i = false) : i ∈ unused :=
    List.mem_filter.mpr ⟨h, by simp [p]⟩
  have sub : s.retired ⊆ unused := by
    intro i hi
    exact mem (s.skipped i hi).1 (s.skipped i hi).2
  have split (xs : List Nat) :
      (xs.filter s.paid).length + (xs.filter (fun i => !s.paid i)).length = xs.length := by
    induction xs with
    | nil => rfl
    | cons i xs ih => cases eq : s.paid i <;> simp [eq] <;> omega
  have eq : cost s + unused.length = s.growth + 1 := (split _).trans s.size
  by_cases z : s.stored = 0
  · obtain ⟨i,hi,hp,hn⟩ := s.free z
    have nd : (i :: s.retired).Nodup := List.nodup_cons.mpr ⟨hn,s.distinct⟩
    have le := nd.length_le_of_subset (List.cons_subset.mpr ⟨mem hi hp,sub⟩)
    rw [List.length_cons] at le
    omega
  · have := s.distinct.length_le_of_subset sub
    omega

inductive Run : Nat → Nat → Nat → Prop where
  | start : Run 1 0 0
  | step {known bank spent} (prev : Run known bank spent)
      (s : Stage) (avail : s.retired.length ≤ bank) :
      Run (known + s.growth) (bank - s.retired.length + s.stored) (spent + cost s)

theorem balance {known bank spent} (r : Run known bank spent) :
    spent + 1 ≤ known + bank := by
  induction r with
  | start => decide
  | step prev s avail ih =>
    have := saving s
    omega

theorem budget {q spent} (r : Run q 0 spent) : spent ≤ q - 1 := by
  have := balance r
  omega

end MathematicalInvention.DeferredPairs
