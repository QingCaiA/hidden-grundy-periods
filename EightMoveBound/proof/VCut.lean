import FlatLine
namespace Dly
open PureGame PureGame.Rigidity Delay Seven ZSix
set_option maxHeartbeats 2400000
variable {S : Nat → Prop} {g : Nat → Nat} {a r b i j k m d n t h : Nat}


/-- The long candidate requires a genuine hit on the new step's first row. -/
theorem vCut (D : Mixed11 S g a r b) (ar : a≤r) (pa : 2≤a) (big : a+r<b)
    (p : Pure g (13*(a+r+b+1))) :
    let m := b%(a+r+1)
    r-a+1≤m ∧ m≤r-a+2 ∧ m<r := by
  let J := a+r+1
  have G := gameOf D
  have f := eastPre D pa ar
  have c := (FifthMask.mark D (t:=a+r+b+1) (by omega) p).2.2.2.2.2
  rw [show a+r+b+1-1-r=b+a by omega,show a+r+b+1-1-b=a+r by omega] at c
  have z := (f (a+r) big).2.2.1
  rw [Nat.mod_eq_of_lt (by omega : a+r<a+r+1)] at z
  have y : Y g (b+a)=3 := by omega
  have x : X g (b+a)≠3 := fun e => (D.line _).2.2.2.2.1 (e.trans y.symm)
  have block : Y g (b+a-1)≠3 := by
    have xx : X g (a-1)=3 := (before D.toBoard D.ha (by omega)).1
    exact fun e => (D.right D.sv (i:=a-1) (j:=b+a-1) (by omega)).1 (xx.trans e.symm)
  have e := G.bitX3 (b+a)
  rw [Nat.add_sub_cancel] at e
  have zb : Z g b=3 := by omega
  have f0 := (G.bitZ3 b).mp zb
  have w : W g (b-1)≠3 := fun v => f0 (.inr (.inl ⟨by omega,v⟩))
  have p1 := (f (b-1) (by omega)).2.2.2
  have m1 := Schedule.step (show 1<J by unfold J;omega) b
  have t1 := Nat.mod_lt (b-1) (show 0<J by unfold J;omega)
  have mr := Nat.mod_lt b (show 0<J by unfold J;omega)
  have bound : J<b ∧ r-a+1≤b%J ∧ b%J<r := by
    have bad : b%J≠r := fun h => eastDeath D pa ar (by omega) h
    have early := Schedule.early (n:=b-1) (L:=J)
    unfold J at *;omega
  refine ⟨bound.2.1,?_,bound.2.2⟩
  by_cases lt : b%J≤r-a+2
  · exact lt
  have xb : X g b=3 := by
    have z1 := (f (b-a) (by omega)).2.2.1
    have y1 := (f (b-1) (by omega)).2.1
    have t := Schedule.step (show a<J by unfold J;omega) b
    have := Nat.mod_lt (b-a) (show 0<J by unfold J;omega)
    have := Schedule.early (n:=b-a) (L:=J)
    rw [G.bitX3];unfold J at *;omega
  have z2 := (f (b-2) (by omega)).2.2.1.mpr (by
    have h := Schedule.step (show 2<J by unfold J;omega) b
    have l := Nat.mod_lt (b-2) (show 0<J by unfold J;omega)
    unfold J at *;omega)
  have yl : Y g (a+r+b-1)≠3 := by
    have n := (D.right D.sv (i:=a+r+b-1) (j:=b-2+(a+r+b+1)) (by omega)).2.1
    unfold Z at n z2
    rw [Nat.mul_add,Nat.add_right_comm _ (13*(a+r+b+1)) 10,p.2] at n
    exact fun o => n (o.trans z2.symm)
  have zl : Z g (b+r)≠3 :=
    fun o => (D.four D.su (i:=b) (j:=b+r) rfl).1 (xb.trans o.symm)
  have xm : X g (a+r+b)=3 := by
    rw [G.bitX3,show a+r+b-a=b+r by omega];omega
  have n := (D.four D.su (i:=a+r+b) (j:=r-1+(a+r+b+1)) (by omega)).1
  unfold Z at n
  rw [Nat.mul_add,Nat.add_right_comm _ (13*(a+r+b+1)) 10,p.2] at n
  exact False.elim (n (xm.trans (D.head (i:=r-1) (by omega)).2.1.symm))
end Dly
