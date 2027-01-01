import LongPeriod
namespace Dly
open PureGame PureGame.Rigidity Delay Seven ZSix
set_option maxHeartbeats 2400000
variable {S : Nat → Prop} {g : Nat → Nat} {a r b i j k m d n t h : Nat}

theorem low3 {u : Nat} {f : Nat → Prop} (p : Mex u f) : u=3 ↔ ¬f 3 := by
  have := p.1
  constructor
  · rintro e;rw [←e];exact p.2.1
  intro e
  exact Nat.le_antisymm (Nat.le_of_not_gt (fun h => e (p.2.2 _ (by decide) h))) this

theorem low4 {u : Nat} {f : Nat → Prop} (p : Mex u f) : u=4 ↔ u≠3 ∧ ¬f 4 := by
  have := p.1
  constructor
  · rintro e;exact ⟨by omega,by rw [←e];exact p.2.1⟩
  rintro ⟨v,e⟩
  exact Nat.le_antisymm (Nat.le_of_not_gt (fun h => e (p.2.2 _ (by decide) h))) (by omega)

theorem gameOf (D : Mixed11 S g a r b) : Game S g a r b :=
  ⟨D.ha.1,D.hr,D.hb,D.ps,D.mex⟩
namespace Game
variable (D : Game S g a r b)
include D

theorem bitX3 (i) : X g i=3 ↔ ¬((a≤i ∧ Z g (i-a)=3) ∨ (1≤i ∧ Y g (i-1)=3)) := by
  have m := low3 (D.mexX i)
  simpa only [Zones.join,Zones.lag,Dly.mark] using m

theorem bitX4 (i) : X g i=4 ↔ X g i≠3 ∧ ¬((a≤i ∧ Z g (i-a)=4) ∨ (1≤i ∧ Y g (i-1)=4)) := by
  have m := low4 (D.mexX i)
  simpa only [Zones.join,Zones.lag,Dly.mark] using m

theorem bitY3 (i) : Y g i=3 ↔ ¬(X g i=3 ∨ (a≤i ∧ W g (i-a)=3) ∨ (1≤i ∧ Z g (i-1)=3) ∨ (b≤i ∧ X g (i-b)=3)) := by
  have m := low3 (D.mexY i)
  simpa only [Zones.join,Zones.lag,Dly.mark,or_assoc] using m

theorem bitY4 (i) : Y g i=4 ↔ Y g i≠3 ∧ ¬(X g i=4 ∨ (a≤i ∧ W g (i-a)=4) ∨ (1≤i ∧ Z g (i-1)=4) ∨ (b≤i ∧ X g (i-b)=4)) := by
  have m := low4 (D.mexY i)
  simpa only [Zones.join,Zones.lag,Dly.mark,or_assoc] using m

theorem bitZ3 (i) : Z g i=3 ↔ ¬(Y g i=3 ∨ (1≤i ∧ W g (i-1)=3) ∨ (r≤i ∧ X g (i-r)=3) ∨ (b≤i ∧ Y g (i-b)=3)) := by
  have m := low3 (D.mexZ i)
  simpa only [Zones.join,Zones.lag,Dly.mark,or_assoc] using m

theorem bitZ4 (i) : Z g i=4 ↔ Z g i≠3 ∧ ¬(Y g i=4 ∨ (1≤i ∧ W g (i-1)=4) ∨ (r≤i ∧ X g (i-r)=4) ∨ (b≤i ∧ Y g (i-b)=4)) := by
  have m := low4 (D.mexZ i)
  simpa only [Zones.join,Zones.lag,Dly.mark,or_assoc] using m

theorem bitW3 (i) : W g i=3 ↔ ¬(Z g i=3 ∨ (r≤i ∧ Y g (i-r)=3) ∨ (b≤i ∧ Z g (i-b)=3)) := by
  have m := low3 (D.mexW i)
  simpa only [Zones.join,Zones.lag,Dly.mark,or_assoc] using m

theorem bitW4 (i) : W g i=4 ↔ W g i≠3 ∧ ¬(Z g i=4 ∨ (r≤i ∧ Y g (i-r)=4) ∨ (b≤i ∧ Z g (i-b)=4)) := by
  have m := low4 (D.mexW i)
  simpa only [Zones.join,Zones.lag,Dly.mark,or_assoc] using m
end Game

theorem copy (D : Mixed11 S g a r b) (m : Nat) (pos : 0<m) (u : Nat) :
    ∃ n, u<n ∧ n%m=0 ∧ Pure g (13*n) := by
  obtain ⟨p,hp⟩ := D.cycle
  let y := p*(u+1)
  have e : u+1≤y := Nat.le_mul_of_pos_left _ hp.1
  have f := Nat.le_mul_of_pos_left y pos
  refine ⟨m*y,by omega,Nat.mul_mod_right _ _,by omega,?_⟩
  intro i
  rw [show 13*(m*y)=p*(13*m*(u+1)) by unfold y;ac_rfl]
  exact times (show From g p 0 from fun j _ => hp.2 j) _ i (by omega)

theorem previous (D : Mixed11 S g a r b) (p : Pure g (13*n))
    (hd : 0<d) (dr : d<r) (db : d≤b) (dn : d+a≤n) (y : Y g (b-d)=4) :
    Z g (n-d-a)=4 := by
  have pa := D.ha.1
  have cp (i c) : g (13*(n+i)+c)=g (13*i+c) := by
    rw [Nat.mul_add,Nat.add_assoc,Nat.add_comm,p.2]
  have x := (D.four D.su (i:=n-d) (j:=n+(r-d)) (by omega)).1
  have u := (D.right D.sv (i:=n-d) (j:=n+(b-d)) (by omega)).1
  have w := (D.four D.su (i:=n-d-1) (j:=n+(r-d-1)) (by omega)).2
  unfold Z at x;unfold Y at u;unfold W at w
  rw [cp] at x u w
  have e := (D.head (i:=r-d) (by omega)).2.1
  have f := (D.head (i:=r-d-1) (by omega)).2.2
  have g0 := (D.line (n-d)).1
  have h := D.getX (i:=n-d) (k:=4) (by decide)
  unfold X Y Z W at *
  omega
end Dly
