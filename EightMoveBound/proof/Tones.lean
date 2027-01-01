import Bits
namespace Cls
namespace Tile
set_option maxHeartbeats 900000
variable {a r u i s p c n old b : Nat}

/- Tags 0,1,2,3,4 stand for the initial, second, interior, extended, and absent block. -/
def extra (a r u c : Nat) := if c=3 then r-a+u else 0
def len (a r u c : Nat) := a+r+1+extra a r u c

def x3 (a r _u c i : Nat) :=
  (c=0 ∧ i<a) ∨
  (c=1 ∧ i≤r) ∨
  (c=2 ∧ i≤r) ∨
  (c=3 ∧ i≤r)
def x4 (a r _u c i : Nat) :=
  (c=0 ∧ a<i) ∨
  (c=1 ∧ r<i) ∨
  (c=2 ∧ r<i) ∨
  (c=3 ∧ r<i ∧ i≤2*r+1)
def y3 (a r u c i : Nat) :=
  (c=0 ∧ r<i ∧ i<a+r) ∨
  (c=1 ∧ r<i ∧ i<a+r) ∨
  (c=2 ∧ r<i ∧ i<a+r) ∨
  (c=3 ∧ r+u≤i ∧ i<2*r+u)
def y4 (a r _u c i : Nat) :=
  (c=0 ∧ i<a) ∨
  (c=1 ∧ 0<i ∧ i<r) ∨
  (c=2 ∧ r<i+a ∧ i<r) ∨
  (c=3 ∧ r<i+a ∧ i<r)
def z3 (a r _u c i : Nat) :=
  (c=0 ∧ i<r) ∨
  (c=1 ∧ r<i+a ∧ i<r) ∨
  (c=2 ∧ r<i+a ∧ i<r) ∨
  (c=3 ∧ r<i+a ∧ i<r)
def z4 (a r _u c i : Nat) :=
  (c=0 ∧ r<i) ∨
  (c=1 ∧ r<i) ∨
  (c=2 ∧ (i+a<r ∨ r<i)) ∨
  (c=3 ∧ (i+a<r ∨ (2*r+2≤i+a ∧ i≤2*r)))
def w3 (a r u c i : Nat) :=
  (c=0 ∧ r≤i) ∨
  (c=1 ∧ (i+a<r ∨ r≤i)) ∨
  (c=2 ∧ (i+a<r ∨ r≤i)) ∨
  (c=3 ∧ (i+a<r ∨ (2*r+u≤i+a ∧ i<2*r+u)))
def w4 (a r _u c i : Nat) :=
  (c=0 ∧ i<r) ∨
  (c=1 ∧ r≤i+a ∧ i<r) ∨
  (c=2 ∧ r≤i+a ∧ i<r) ∨
  (c=3 ∧ r≤i+a ∧ i+a≤2*r)

abbrev Mask := Nat → Nat → Nat → Nat → Nat → Prop

def near (F : Mask) (a r u p c i d : Nat) :=
  (d≤i ∧ F a r u c (i-d)) ∨ (i<d ∧ F a r u p (len a r u p+i-d))

def far (F : Mask) (a r u c n old i : Nat) :=
  (extra a r u c≤i ∧ F a r u n (i-extra a r u c)) ∨
  (i<extra a r u c ∧ F a r u old (a+r+1+i))

def Sound (a r u : Nat) := 2≤a ∧ a≤r ∧ 1≤u ∧ u≤2 ∧ u<a
def Shape (a r p c n old : Nat) :=
  (c=0 ∧ ((p=4 ∧ n=4) ∨ (p=3 ∧ (n=1 ∨ (n=3 ∧ r=a))))) ∨
  (c=1 ∧ p=0 ∧ (n=4 ∨ n=2 ∨ n=3)) ∨
  (c=2 ∧ (p=1 ∨ p=2) ∧ (n=4 ∨ n=2 ∨ n=3)) ∨
  (c=3 ∧ ((p=0 ∧ r=a) ∨ p=1 ∨ p=2) ∧ n=0 ∧ (old=3 ∨ old=4))

theorem lawx3 (ok : Sound a r u) (sc : Shape a r p c n old) (lt : i<len a r u c) :
    x3 a r u c i ↔ ¬(near z3 a r u p c i a ∨ near y3 a r u p c i 1) := by
  unfold Sound at ok
  rcases sc with ⟨rfl,⟨rfl,rfl⟩|⟨rfl,rfl|⟨rfl,h⟩⟩⟩|
    ⟨rfl,rfl,rfl|rfl|rfl⟩|⟨rfl,rfl|rfl,rfl|rfl|rfl⟩|
    ⟨rfl,⟨rfl,h⟩|rfl|rfl,rfl,rfl|rfl⟩
  all_goals
    simp [len,extra,near,x3,y3,z3] at lt ⊢
    omega

theorem lawx4 (ok : Sound a r u) (sc : Shape a r p c n old) (lt : i<len a r u c) :
    x4 a r u c i ↔ ¬x3 a r u c i ∧ ¬(near z4 a r u p c i a ∨ near y4 a r u p c i 1) := by
  unfold Sound at ok
  rcases sc with ⟨rfl,⟨rfl,rfl⟩|⟨rfl,rfl|⟨rfl,h⟩⟩⟩|
    ⟨rfl,rfl,rfl|rfl|rfl⟩|⟨rfl,rfl|rfl,rfl|rfl|rfl⟩|
    ⟨rfl,⟨rfl,h⟩|rfl|rfl,rfl,rfl|rfl⟩
  all_goals
    simp [len,extra,near,x3,x4,y4,z4] at lt ⊢
    omega

theorem lawy3 (ok : Sound a r u) (sc : Shape a r p c n old) (lt : i<len a r u c) :
    y3 a r u c i ↔ ¬(x3 a r u c i ∨ near w3 a r u p c i a ∨ near z3 a r u p c i 1 ∨ far x3 a r u c n old i) := by
  unfold Sound at ok
  rcases sc with ⟨rfl,⟨rfl,rfl⟩|⟨rfl,rfl|⟨rfl,h⟩⟩⟩|
    ⟨rfl,rfl,rfl|rfl|rfl⟩|⟨rfl,rfl|rfl,rfl|rfl|rfl⟩|
    ⟨rfl,⟨rfl,h⟩|rfl|rfl,rfl,rfl|rfl⟩
  all_goals
    simp [len,extra,near,far,w3,x3,y3,z3] at lt ⊢
    omega

theorem lawy4 (ok : Sound a r u) (sc : Shape a r p c n old) (lt : i<len a r u c) :
    y4 a r u c i ↔ ¬y3 a r u c i ∧ ¬(x4 a r u c i ∨ near w4 a r u p c i a ∨ near z4 a r u p c i 1 ∨ far x4 a r u c n old i) := by
  unfold Sound at ok
  rcases sc with ⟨rfl,⟨rfl,rfl⟩|⟨rfl,rfl|⟨rfl,h⟩⟩⟩|
    ⟨rfl,rfl,rfl|rfl|rfl⟩|⟨rfl,rfl|rfl,rfl|rfl|rfl⟩|
    ⟨rfl,⟨rfl,h⟩|rfl|rfl,rfl,rfl|rfl⟩
  all_goals
    simp [len,extra,near,far,w4,x4,y3,y4,z4] at lt ⊢
    omega

theorem lawz3 (ok : Sound a r u) (sc : Shape a r p c n old) (lt : i<len a r u c) :
    z3 a r u c i ↔ ¬(y3 a r u c i ∨ near w3 a r u p c i 1 ∨ near x3 a r u p c i r ∨ far y3 a r u c n old i) := by
  unfold Sound at ok
  rcases sc with ⟨rfl,⟨rfl,rfl⟩|⟨rfl,rfl|⟨rfl,h⟩⟩⟩|
    ⟨rfl,rfl,rfl|rfl|rfl⟩|⟨rfl,rfl|rfl,rfl|rfl|rfl⟩|
    ⟨rfl,⟨rfl,h⟩|rfl|rfl,rfl,rfl|rfl⟩
  all_goals
    simp [len,extra,near,far,w3,x3,y3,z3] at lt ⊢
    omega

theorem lawz4 (ok : Sound a r u) (sc : Shape a r p c n old) (lt : i<len a r u c) :
    z4 a r u c i ↔ ¬z3 a r u c i ∧ ¬(y4 a r u c i ∨ near w4 a r u p c i 1 ∨ near x4 a r u p c i r ∨ far y4 a r u c n old i) := by
  unfold Sound at ok
  rcases sc with ⟨rfl,⟨rfl,rfl⟩|⟨rfl,rfl|⟨rfl,h⟩⟩⟩|
    ⟨rfl,rfl,rfl|rfl|rfl⟩|⟨rfl,rfl|rfl,rfl|rfl|rfl⟩|
    ⟨rfl,⟨rfl,h⟩|rfl|rfl,rfl,rfl|rfl⟩
  all_goals
    simp [len,extra,near,far,w4,x4,y4,z3,z4] at lt ⊢
    omega

theorem laww3 (ok : Sound a r u) (sc : Shape a r p c n old) (lt : i<len a r u c) :
    w3 a r u c i ↔ ¬(z3 a r u c i ∨ near y3 a r u p c i r ∨ far z3 a r u c n old i) := by
  unfold Sound at ok
  rcases sc with ⟨rfl,⟨rfl,rfl⟩|⟨rfl,rfl|⟨rfl,h⟩⟩⟩|
    ⟨rfl,rfl,rfl|rfl|rfl⟩|⟨rfl,rfl|rfl,rfl|rfl|rfl⟩|
    ⟨rfl,⟨rfl,h⟩|rfl|rfl,rfl,rfl|rfl⟩
  all_goals
    simp [len,extra,near,far,w3,y3,z3] at lt ⊢
    omega

theorem laww4 (ok : Sound a r u) (sc : Shape a r p c n old) (lt : i<len a r u c) :
    w4 a r u c i ↔ ¬w3 a r u c i ∧ ¬(z4 a r u c i ∨ near y4 a r u p c i r ∨ far z4 a r u c n old i) := by
  unfold Sound at ok
  rcases sc with ⟨rfl,⟨rfl,rfl⟩|⟨rfl,rfl|⟨rfl,h⟩⟩⟩|
    ⟨rfl,rfl,rfl|rfl|rfl⟩|⟨rfl,rfl|rfl,rfl|rfl|rfl⟩|
    ⟨rfl,⟨rfl,h⟩|rfl|rfl,rfl,rfl|rfl⟩
  all_goals
    simp [len,extra,near,far,w3,w4,y4,z4] at lt ⊢
    omega
end Tile
end Cls
