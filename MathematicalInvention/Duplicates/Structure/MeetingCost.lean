import Std

/-!
# The error charge at the first common ancestor
Leaf weights are integer units, so rational probabilities use a common denominator.
127.2 Charging the meeting gate
https://github.com/SamMausberg/mathematical-invention/blob/main/tex/duplicates/structure/first-join.tex#L35 · tree:cost · MeetingCost.total
-/

namespace MathematicalInvention.MeetingCost

inductive Tree where
  | leaf (cost : Nat)
  | gate (left right : Tree)

open Tree

def size : Tree → Nat
  | leaf _ => 1
  | gate t u => size t + size u

def weight : Tree → Nat
  | leaf w => w
  | gate t u => weight t + weight u

def charge : Tree → Nat
  | leaf _ => 0
  | gate t u => charge t + charge u + size u * weight t + size t * weight u

theorem total (t : Tree) : charge t + weight t = size t * weight t := by
  induction t with
  | leaf w => simp [charge, weight, size]
  | gate t u ht hu =>
    simp only [charge, weight, size, Nat.add_mul, Nat.mul_add]
    omega

def badPairs (test : Tree → Tree → Nat) : Tree → Nat
  | leaf _ => 0
  | gate t u => badPairs test t + badPairs test u + test t u

theorem bound (test : Tree → Tree → Nat) (k : Nat)
    (localBound : ∀ t u, test t u ≤ k * (size u * weight t + size t * weight u))
    (t : Tree) : badPairs test t + k * weight t ≤ k * (size t * weight t) := by
  have aux : badPairs test t ≤ k * charge t := by
    induction t with
    | leaf w => simp [badPairs]
    | gate t u ht hu =>
      have h := localBound t u
      simp only [badPairs, charge, Nat.mul_add] at h ⊢
      omega
  rw [← total, Nat.mul_add]
  exact Nat.add_le_add_right aux _

def minimum : Tree → Nat
  | leaf w => w
  | gate t u => min (minimum t) (minimum u)

def incoming : Tree → Nat
  | leaf _ => 0
  | gate t u => incoming t + incoming u + minimum t + minimum u

theorem minima (t : Tree) :
    incoming t + 2 * minimum t ≤ 2 * weight t := by
  induction t with
  | leaf w => simp [incoming, minimum, weight]
  | gate t u ht hu =>
    simp only [incoming, minimum, weight]
    omega


end MathematicalInvention.MeetingCost
