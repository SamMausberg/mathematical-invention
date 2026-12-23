import Std

/-!
# Preserving failures under erasure
Indices distinguish equal rows. For each omitted failure, every layer
must contain a failure. For linear tests this follows by generation.
132.1 Retaining disagreements
https://github.com/SamMausberg/mathematical-invention/blob/main/tex/identification/design/integral-certificates.tex#L3 · cert:layers · RelationLayers.preserve
-/

namespace MathematicalInvention.RelationLayers

variable {X : Type}

def Apart (ls : List (List X)) :=
  ls.Pairwise (fun a b => ∀ x ∈ a, x ∉ b)

theorem witnesses (ls : List (List X)) (dis : Apart ls) (fails : X → Prop)
    (hit : ∀ layer ∈ ls, ∃ x ∈ layer, fails x) :
    ∃ ws : List X, ws.Nodup ∧ ws.length = ls.length ∧
      ∀ x ∈ ws, x ∈ ls.flatten ∧ fails x := by
  induction ls with
  | nil => exact ⟨[], by simp⟩
  | cons l ls ih =>
    obtain ⟨sep,rest⟩ := List.pairwise_cons.mp dis
    obtain ⟨x,hx,bad⟩ := hit l (by simp)
    obtain ⟨ws,nd,len,hw⟩ := ih rest (fun a ha => hit a (by simp [ha]))
    have out : x ∉ ws := by
      intro h
      obtain ⟨b,hb,mem⟩ := List.mem_flatten.mp (hw x h).1
      exact sep b hb x hx mem
    refine ⟨x :: ws, List.nodup_cons.mpr ⟨out,nd⟩, by simp [len], ?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with eq | h
    · subst y; simp [hx,bad]
    · exact ⟨by simp [(hw y h).1], (hw y h).2⟩

theorem preserve (ls : List (List X)) (dis : Apart ls) (fails : X → Prop)
    (generated : ∀ x, x ∉ ls.flatten → fails x →
      ∀ layer ∈ ls, ∃ y ∈ layer, fails y)
    (erased : List X) (budget : erased.length < ls.length)
    (ok : ∀ x ∈ ls.flatten, x ∉ erased → ¬fails x) :
    ∀ x, x ∉ erased → ¬fails x := by
  classical
  intro x live bad
  by_cases mem : x ∈ ls.flatten
  · exact ok x mem live bad
  obtain ⟨ws,nd,len,h⟩ := witnesses ls dis fails (generated x mem bad)
  have sub : ws ⊆ erased := by
    intro y hy
    apply Classical.byContradiction
    intro no
    exact ok y (h y hy).1 no (h y hy).2
  have := nd.length_le_of_subset sub
  omega

end MathematicalInvention.RelationLayers
