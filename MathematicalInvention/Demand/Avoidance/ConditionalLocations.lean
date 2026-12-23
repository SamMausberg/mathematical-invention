import Std

/-!
# Two tables sharing one selector
Forms use the five bits a,b,u,c,v in increasing order.
220.2 Switching on a common bit
https://github.com/SamMausberg/mathematical-invention/blob/main/tex/demand/avoidance/conditional-locations.tex#L58 · seven:upper · Switching.exact
-/
namespace MathematicalInvention.Switching

abbrev Slot := Nat × Nat × Nat

def A : List Slot :=
  List.replicate 4 (16,1,9) ++ [(16,20,23),(27,31,28),(5,20,23),(5,31,28)] ++
  List.replicate 3 (14,10,9) ++ List.replicate 3 (5,10,9)

def B : List Slot :=
  List.replicate 4 (4,1,3) ++ [(4,20,29),(17,31,22),(17,20,29),(15,31,22)] ++
  List.replicate 3 (26,10,3) ++ List.replicate 3 (17,10,3)

def demands := [2,3,4,7,5,6,8,9,16,25,17,24]

def evalRow (j : Nat) (s : Slot) : Nat :=
  (if j.testBit 0 then s.1 else 0) ^^^
  (if j.testBit 1 then s.2.1 else 0) ^^^
  (if j.testBit 2 then s.2.2 else 0)

def saving (T : List Slot) (d : Nat) :=
  ((List.range 8).map fun j => T.countP (fun s => evalRow j s == d)).foldl max 0

theorem selector : A.map (evalRow 2) = B.map (evalRow 2) := by decide

set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

theorem first : demands.map (saving A) = [0,10,5,5,5,5,4,10,5,5,5,5] := by decide +kernel

theorem second : demands.map (saving B) = [4,10,5,5,5,5,0,10,5,5,5,5] := by decide +kernel

theorem exact :
    let s := List.zipWith min (demands.map (saving A)) (demands.map (saving B))
    s[0]? = some 0 ∧ s[6]? = some 0 ∧ 12*A.length-s.sum = 108 := by
  rw [first, second]
  decide

theorem fiber {X Y : Type} (f g : X → Y) (bit : Y → Bool)
    (shared : ∀ x, bit (f x) = bit (g x)) (x : X) (s : Y) :
    (if bit (f x) then g x else f x) = s ↔ (if bit s then g x else f x) = s := by
  by_cases h : bit (f x) = bit s
  · rw [h]
  · have a : f x ≠ s := fun e => h (congrArg bit e)
    have b : g x ≠ s := fun e => h ((shared x).trans (congrArg bit e))
    split <;> split <;> simp [a,b]

end MathematicalInvention.Switching
