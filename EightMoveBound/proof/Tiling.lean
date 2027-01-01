import Tones
namespace Cls
namespace Tile
set_option maxHeartbeats 900000
variable {a r u i s p c n old b : Nat}

open Dly ZSix
variable {S : Nat → Prop} {g : Nat → Nat}
def Pattern (g : Nat → Nat) (a r u s c i : Nat) :=
  (X g (s+i)= 3 ↔ x3 a r u c i) ∧
  (X g (s+i)= 4 ↔ x4 a r u c i) ∧
  (Y g (s+i)= 3 ↔ y3 a r u c i) ∧
  (Y g (s+i)= 4 ↔ y4 a r u c i) ∧
  (Z g (s+i)= 3 ↔ z3 a r u c i) ∧
  (Z g (s+i)= 4 ↔ z4 a r u c i) ∧
  (W g (s+i)= 3 ↔ w3 a r u c i) ∧
  (W g (s+i)= 4 ↔ w4 a r u c i)

def Full (g : Nat → Nat) (a r u s c : Nat) :=
  ∀ i, i<len a r u c → Pattern g a r u s c i

def Source (g : Nat → Nat) (a r u p s : Nat) :=
  (p=4 ∧ s=0) ∨ ∃ t, s=t+len a r u p ∧ Full g a r u t p

def Long (g : Nat → Nat) (a r u b c s n old : Nat) :=
  ((n=4 ∧ s+len a r u c≤b) ∨
    ∃ t, s+extra a r u c=b+t ∧ Full g a r u t n) ∧
  (extra a r u c=0 ∨ (old=4 ∧ s+extra a r u c≤b) ∨
    (old=3 ∧ extra a r u c=r-a+u ∧
      ∃ v, s=b+v+(a+r+1) ∧ Full g a r u v old))

theorem shortRead {F : Mask} {f : Nat → Nat} {k d : Nat}
    (empty : ∀ i, ¬ F a r u 4 i)
    (read : ∀ s c i, Pattern g a r u s c i → (f (s+i)=k ↔ F a r u c i))
    (src : Source g a r u p s) (past : ∀ j, j<i → Pattern g a r u s c j)
    (pos : 0<d) (bd : d≤a+r+1) :
    (d≤s+i ∧ f (s+i-d)=k ↔ near F a r u p c i d) := by
  unfold near
  by_cases m : d≤i
  · rw [show s+i-d=s+(i-d) by omega,read _ _ _ (past _ (by omega))]
    simp [m,show ¬i<d by omega,show d≤s+i by omega]
  rcases src with ⟨rfl,rfl⟩|⟨t,e,h⟩
  · simp [empty,m]
  have sz : d≤len a r u p := by unfold len;omega
  rw [show s+i-d=t+(len a r u p+i-d) by omega,read _ _ _ (h _ (by omega))]
  simp [m,show i<d by omega,show d≤s+i by omega]

theorem longRead {F : Mask} {f : Nat → Nat} {k : Nat}
    (empty : ∀ i, ¬ F a r u 4 i)
    (read : ∀ s c i, Pattern g a r u s c i → (f (s+i)=k ↔ F a r u c i))
    (src : Long g a r u b c s n old) (lt : i<len a r u c) :
    (b≤s+i ∧ f (s+i-b)=k ↔ far F a r u c n old i) := by
  unfold far
  by_cases m : extra a r u c≤i
  · simp only [m,true_and,Nat.not_lt.mpr m,false_and,or_false]
    rcases src.1 with ⟨rfl,l⟩|⟨t,e,h⟩
    · simp [empty,show ¬b≤s+i by omega]
    have sz : i-extra a r u c<len a r u n := by unfold len at *;omega
    rw [show s+i-b=t+(i-extra a r u c) by omega,read _ _ _ (h _ sz)]
    simp [show b≤s+i by omega]
  simp only [m,false_and,false_or,show i<extra a r u c by omega,true_and]
  rcases src.2 with l|⟨rfl,l⟩|⟨rfl,l,v,e,h⟩
  · omega
  · simp [empty,show ¬b≤s+i by omega]
  have sz : a+r+1+i<len a r u 3 := by simp [len,extra];omega
  rw [show s+i-b=v+(a+r+1+i) by omega,read _ _ _ (h _ sz)]
  simp [show b≤s+i by omega]

theorem build (D : Game S g a r b) (ok : Sound a r u) (sc : Shape a r p c n old)
    (src : Source g a r u p s) (lg : Long g a r u b c s n old) :
    Full g a r u s c := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro lt
    have past (j) (l : j<i) := ih j l (by omega)
    have Rx3 (s c i) (t : Pattern g a r u s c i) := t.1
    have Ex3 (i) : ¬x3 a r u 4 i := by simp [x3]
    have Rx4 (s c i) (t : Pattern g a r u s c i) := t.2.1
    have Ex4 (i) : ¬x4 a r u 4 i := by simp [x4]
    have Ry3 (s c i) (t : Pattern g a r u s c i) := t.2.2.1
    have Ey3 (i) : ¬y3 a r u 4 i := by simp [y3]
    have Ry4 (s c i) (t : Pattern g a r u s c i) := t.2.2.2.1
    have Ey4 (i) : ¬y4 a r u 4 i := by simp [y4]
    have Rz3 (s c i) (t : Pattern g a r u s c i) := t.2.2.2.2.1
    have Ez3 (i) : ¬z3 a r u 4 i := by simp [z3]
    have Rz4 (s c i) (t : Pattern g a r u s c i) := t.2.2.2.2.2.1
    have Ez4 (i) : ¬z4 a r u 4 i := by simp [z4]
    have Rw3 (s c i) (t : Pattern g a r u s c i) := t.2.2.2.2.2.2.1
    have Ew3 (i) : ¬w3 a r u 4 i := by simp [w3]
    have Rw4 (s c i) (t : Pattern g a r u s c i) := t.2.2.2.2.2.2.2
    have Ew4 (i) : ¬w4 a r u 4 i := by simp [w4]
    have Lx3 : (X g (s+i)= 3 ↔ x3 a r u c i) := by
      rw [Dly.Game.bitX3 D,
        lawx3 ok sc lt,
        shortRead Ez3 Rz3 src past (d:=a) D.pa (by omega),
        shortRead Ey3 Ry3 src past (d:=1) (by decide) (by omega)]
    have Lx4 : (X g (s+i)= 4 ↔ x4 a r u c i) := by
      rw [Dly.Game.bitX4 D,
        lawx4 ok sc lt,
        Ne,
        Lx3,
        shortRead Ez4 Rz4 src past (d:=a) D.pa (by omega),
        shortRead Ey4 Ry4 src past (d:=1) (by decide) (by omega)]
    have Ly3 : (Y g (s+i)= 3 ↔ y3 a r u c i) := by
      rw [Dly.Game.bitY3 D,
        lawy3 ok sc lt,
        Lx3,
        shortRead Ew3 Rw3 src past (d:=a) D.pa (by omega),
        shortRead Ez3 Rz3 src past (d:=1) (by decide) (by omega),
        longRead Ex3 Rx3 lg lt]
    have Ly4 : (Y g (s+i)= 4 ↔ y4 a r u c i) := by
      rw [Dly.Game.bitY4 D,
        lawy4 ok sc lt,
        Ne,
        Ly3,
        Lx4,
        shortRead Ew4 Rw4 src past (d:=a) D.pa (by omega),
        shortRead Ez4 Rz4 src past (d:=1) (by decide) (by omega),
        longRead Ex4 Rx4 lg lt]
    have Lz3 : (Z g (s+i)= 3 ↔ z3 a r u c i) := by
      rw [Dly.Game.bitZ3 D,
        lawz3 ok sc lt,
        Ly3,
        shortRead Ew3 Rw3 src past (d:=1) (by decide) (by omega),
        shortRead Ex3 Rx3 src past (d:=r) D.pr (by omega),
        longRead Ey3 Ry3 lg lt]
    have Lz4 : (Z g (s+i)= 4 ↔ z4 a r u c i) := by
      rw [Dly.Game.bitZ4 D,
        lawz4 ok sc lt,
        Ne,
        Lz3,
        Ly4,
        shortRead Ew4 Rw4 src past (d:=1) (by decide) (by omega),
        shortRead Ex4 Rx4 src past (d:=r) D.pr (by omega),
        longRead Ey4 Ry4 lg lt]
    have Lw3 : (W g (s+i)= 3 ↔ w3 a r u c i) := by
      rw [Dly.Game.bitW3 D,
        laww3 ok sc lt,
        Lz3,
        shortRead Ey3 Ry3 src past (d:=r) D.pr (by omega),
        longRead Ez3 Rz3 lg lt]
    have Lw4 : (W g (s+i)= 4 ↔ w4 a r u c i) := by
      rw [Dly.Game.bitW4 D,
        laww4 ok sc lt,
        Ne,
        Lw3,
        Lz4,
        shortRead Ey4 Ry4 src past (d:=r) D.pr (by omega),
        longRead Ez4 Rz4 lg lt]
    exact ⟨Lx3,Lx4,Ly3,Ly4,Lz3,Lz4,Lw3,Lw4⟩
end Tile
end Cls
