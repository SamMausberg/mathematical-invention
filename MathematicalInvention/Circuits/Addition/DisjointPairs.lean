import Std

/-!
# Conflicting directions on five colors

The two omitted colors are the first and second coordinates. After
fixing both subtree symbols the four possible partial sums share
one decoder on the remaining parity pattern.
103.2 Disjoint pairs
https://github.com/SamMausberg/mathematical-invention/blob/main/tex/circuits/addition/five-colors.tex#L55 · five:disjoint · DisjointPairs.conflict
-/

namespace MathematicalInvention.DisjointPairs

structure Mask where
  a : Bool
  b : Bool
  c : Bool
  d : Bool
  e : Bool
deriving DecidableEq

def plus (u v : Mask) : Mask :=
  ⟨u.a ^^ v.a, u.b ^^ v.b, u.c ^^ v.c, u.d ^^ v.d, u.e ^^ v.e⟩

def size (u : Mask) : Nat :=
  u.a.toNat + u.b.toNat + u.c.toNat + u.d.toNat + u.e.toNat

def first : Mask := ⟨true, false, false, false, false⟩
def second : Mask := ⟨false, true, false, false, false⟩
def h : Mask := ⟨false, true, true, true, true⟩
def k : Mask := ⟨true, false, true, true, true⟩

def select (u : Mask) (x y : Bool) : Mask :=
  let v := if x then plus u h else u
  if y then plus v k else v

def available (r : Nat) (v : Mask) : Prop := size v ≤ r ∧ size v % 2 = r % 2

private theorem short (u : Mask) :
    ∃ x y : Bool, ∃ v : Mask, size v ≤ 2 ∧ size v % 2 = (size u + 1) % 2 ∧
      plus (select u x y) v = first ∧ plus (select u (!x) (!y)) v = second := by
  have cases : ∀ a b c d e : Bool, ∃ x y : Bool,
      let z := Mask.mk a b c d e
      let v := plus (select z x y) first
      size v ≤ 2 ∧ size v % 2 = (size z + 1) % 2 ∧
        plus (select z x y) v = first ∧ plus (select z (!x) (!y)) v = second := by
    decide +kernel
  obtain ⟨x, y, ok⟩ := cases u.a u.b u.c u.d u.e
  exact ⟨x, y, plus (select u x y) first, ok⟩

theorem conflict (u : Mask) (r : Nat) (spare : 0 < r) (odd : (size u + r) % 2 = 1)
    (decode : Mask → Mask)
    (correct : ∀ x y v, available r v → size (plus (select u x y) v) = 1 →
      decode v = plus (select u x y) v) : False := by
  obtain ⟨x, y, v, bound, parity, one, two⟩ := short u
  have fits : available r v := by unfold available; omega
  have f := correct x y v fits (by rw [one]; rfl)
  have s := correct (!x) (!y) v fits (by rw [two]; rfl)
  have impossible : first = second := one.symm.trans (f.symm.trans (s.trans two))
  exact (by decide : first ≠ second) impossible

end MathematicalInvention.DisjointPairs
