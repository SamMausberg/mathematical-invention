import Std

/-!
# Exact charge tables

An entry is represented by the costs below its maximum. The empty set
represents impossibility. No upper bound on costs or finiteness is needed.
211.2 Price at every depth
https://github.com/SamMausberg/mathematical-invention/blob/main/tex/reading/depth/depth-recurrence.tex#L49 · price:array · Offsets.chain
-/
namespace MathematicalInvention.Offsets

variable {M S X Y : Type} [Add M]

structure Region (M S X : Type) where
  out : X → S
  total : X → M
  cost : X → M → Nat

def covers (r : Region M S X) (q : S) (v m : M) (c : Nat) :=
  ∃ x, r.out x = q ∧ r.total x = v ∧ c ≤ r.cost x m

def join (a : Region M S X) (b : Region M S Y) (g : S → S → S) :
    Region M S (X × Y) where
  out p := g (a.out p.1) (b.out p.2)
  total p := a.total p.1 + b.total p.2
  cost p m := a.cost p.1 m + b.cost p.2 (m+a.total p.1)

theorem merge (a : Region M S X) (b : Region M S Y) (g : S → S → S)
    (q : S) (v m : M) (c : Nat) :
    covers (join a b g) q v m c ↔
    ∃ i j u w l r, g i j = q ∧ u+w=v ∧ c ≤ l+r ∧
      covers a i u m l ∧ covers b j w (m+u) r := by
  constructor
  · rintro ⟨⟨x,y⟩,h,t,z⟩
    exact ⟨_,_,_,_,_,_,h,t,z,⟨x,rfl,rfl,Nat.le_refl _⟩,⟨y,rfl,rfl,Nat.le_refl _⟩⟩
  · rintro ⟨_,_,_,_,_,_,h,t,z,⟨x,rfl,rfl,hx⟩,⟨y,rfl,rfl,hy⟩⟩
    exact ⟨(x,y),h,t,Nat.le_trans z (Nat.add_le_add hx hy)⟩

structure Block (M S Y : Type) where
  signal : S → Y → S
  added : Y → M

def reaches (b : Block M S Y) (i j : S) (v : M) :=
  ∃ y, b.signal i y = j ∧ b.added y = v

def append (a : Region M S X) (b : Block M S Y) (d : M → S → S → Nat) :
    Region M S (X × Y) where
  out p := b.signal (a.out p.1) p.2
  total p := a.total p.1 + b.added p.2
  cost p m := a.cost p.1 m +
    d (m+a.total p.1) (a.out p.1) (b.signal (a.out p.1) p.2)

theorem chain (a : Region M S X) (b : Block M S Y) (d : M → S → S → Nat)
    (q : S) (v m : M) (c : Nat) :
    covers (append a b d) q v m c ↔
    ∃ i u w l, u+w=v ∧ c ≤ l+d (m+u) i q ∧
      covers a i u m l ∧ reaches b i q w := by
  constructor
  · rintro ⟨⟨x,y⟩,rfl,t,z⟩
    exact ⟨_,_,_,_,t,z,⟨x,rfl,rfl,Nat.le_refl _⟩,⟨y,rfl,rfl⟩⟩
  · rintro ⟨_,_,_,_,t,z,⟨x,rfl,rfl,hx⟩,⟨y,rfl,rfl⟩⟩
    exact ⟨(x,y),rfl,t,Nat.le_trans z (Nat.add_le_add_right hx _)⟩

theorem replace {Z : Type} (a : Region M S X) (b : Block M S Y) (e : Block M S Z)
    (h : ∀ i j w, reaches b i j w ↔ reaches e i j w)
    (d : M → S → S → Nat) (q : S) (v m : M) (c : Nat) :
    covers (append a b d) q v m c ↔ covers (append a e d) q v m c := by
  simp only [chain, h]

end MathematicalInvention.Offsets
