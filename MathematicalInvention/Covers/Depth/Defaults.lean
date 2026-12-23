import Std

/-!
# Independent inactive pairs
165.1 Opposite defaults
https://github.com/SamMausberg/mathematical-invention/blob/main/tex/covers/depth/three-depths.tex#L11 · cover:defaults · Defaults.impossible
-/
namespace MathematicalInvention.Defaults

abbrev Triple := Fin 3 → Bool

def Compatible (x y : Triple) := ∀ i j, i ≠ j → x i ≠ y j

theorem constant (x y : Triple) (ok : Compatible x y) (i j : Fin 3) :
    x i = x j := by
  obtain ⟨k,hi,hj⟩ : ∃ k : Fin 3, i ≠ k ∧ j ≠ k := by
    by_cases h : i ≠ 0 ∧ j ≠ 0
    · exact ⟨0,h⟩
    by_cases h' : i ≠ 1 ∧ j ≠ 1
    · exact ⟨1,h'⟩
    exact ⟨2,by omega,by omega⟩
  have a := ok _ _ hi
  have b := ok _ _ hj
  cases ex : x i <;> cases ey : x j <;> cases ez : y k <;> simp_all

theorem impossible (x y z : Triple) (xy : Compatible x y) (xz : Compatible x z)
    (yz : Compatible y z) : False := by
  have a := xy 0 1 (by decide)
  have b := xz 0 2 (by decide)
  have c := yz 1 2 (by decide)
  cases hx : x 0 <;> cases hy : y 1 <;> cases hz : z 2 <;> simp_all

end MathematicalInvention.Defaults
