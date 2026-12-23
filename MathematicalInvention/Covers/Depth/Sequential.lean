import Std

/-!
# From safe covers to readers and back

A fixed state set may contain unused slots. The question is a relation
between a summary and a required output, with no requirement off its domain.
161.3 Endpoint prices and copies
https://github.com/SamMausberg/mathematical-invention/blob/main/tex/covers/depth/tree-depth.tex#L108 · cover:prices · Sequential.equivalence
-/
namespace MathematicalInvention.Sequential

variable {M A S Y : Type}

def scan (start : M) (step : M → A → M) : List A → M :=
  List.foldl step start

theorem appendLetter (start : M) (step : M → A → M) (xs : List A) (x : A) :
    scan start step (xs ++ [x]) = step (scan start step xs) x := by
  simp [scan, List.foldl_append]

theorem equivalence (S : Type) (start : M) (add : M → A → M)
    (generated : ∀ m, ∃ xs, scan start add xs = m)
    (ask : M → Y → Prop) :
    (∃ (s : S) (next : S → A → S) (out : S → Y),
      ∀ xs y, ask (scan start add xs) y → out (scan s next xs) = y) ↔
    (∃ (mem : S → M → Prop) (out : S → Y),
      (∀ m, ∃ i, mem i m) ∧
      (∀ i a, ∃ j, ∀ m, mem i m → mem j (add m a)) ∧
      (∀ i m y, mem i m → ask m y → out i = y)) := by
  constructor
  · rintro ⟨s,next,out,ok⟩
    refine ⟨fun i m => ∃ xs, scan s next xs = i ∧ scan start add xs = m,
      out, ?_, ?_, ?_⟩
    · intro m
      obtain ⟨xs,h⟩ := generated m
      exact ⟨_,xs,rfl,h⟩
    · intro i a
      refine ⟨next i a, ?_⟩
      rintro m ⟨xs,rfl,rfl⟩
      exact ⟨xs ++ [a],appendLetter ..,appendLetter ..⟩
    · rintro i m y ⟨xs,rfl,rfl⟩
      exact ok xs y
  · rintro ⟨mem,out,cover,moves,safe⟩
    obtain ⟨s,h⟩ := cover start
    let next := fun i a => Classical.choose (moves i a)
    have follow (xs : List A) (i m) (hm : mem i m) :
        mem (scan i next xs) (scan m add xs) := by
      induction xs generalizing i m with
      | nil => exact hm
      | cons a xs ih => exact ih (next i a) (add m a) (Classical.choose_spec (moves i a) m hm)
    exact ⟨s,next,out,fun xs y => safe _ _ y (follow xs s start h)⟩

end MathematicalInvention.Sequential
