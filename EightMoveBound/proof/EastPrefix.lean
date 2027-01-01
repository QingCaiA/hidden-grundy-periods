import West
namespace Dly
open PureGame PureGame.Rigidity Delay Seven ZSix
set_option maxHeartbeats 2400000
variable {S : Nat → Prop} {g : Nat → Nat} {a r b i j k m d n t h : Nat}

open ZSix.Schedule

theorem eastPre (D : Mixed11 S g a r b) (pa : 2≤a) (ar : a≤r) (i) (lt : i<b) :
    let m := i%(a+r+1)
    (X g i=3 ↔ i<a ∨ (a+r+1≤i ∧ m≤r)) ∧
    (Y g i=3 ↔ r<m ∧ m<a+r) ∧
    (Z g i=3 ↔ m<r ∧ (i<a+r+1 ∨ r<m+a)) ∧
    (W g i=3 ↔ r≤m ∨ (a+r+1≤i ∧ m+a<r)) := by
  have pos := D.ha.1;have pr := D.hr;have pb := D.hb
  have G := gameOf D
  have calc0 (i) (lt : i<b) : (X g i=3 ↔ x a r i) ∧ (Y g i=3 ↔ y a r i) ∧
      (Z g i=3 ↔ z a r i) ∧ (W g i=3 ↔ w a r i) := by
    induction i using Nat.strongRecOn with
    | ind i ih =>
      have prev (d) (p : 0<d) :
          ((d≤i ∧ X g (i-d)=3) ↔ d≤i ∧ x a r (i-d)) ∧
          ((d≤i ∧ Y g (i-d)=3) ↔ d≤i ∧ y a r (i-d)) ∧
          ((d≤i ∧ Z g (i-d)=3) ↔ d≤i ∧ z a r (i-d)) ∧
          ((d≤i ∧ W g (i-d)=3) ↔ d≤i ∧ w a r (i-d)) := by
        by_cases q : d≤i
        · obtain ⟨e,f,h,k⟩ := ih (i-d) (by omega) (by omega)
          simp only [e,f,h,k,iff_self,and_self]
        simp [q]
      have u := prev 1 (by decide)
      have v := prev a pos
      have t := prev r pr
      have xx : X g i=3 ↔ x a r i := by
        rw [G.bitX3,v.2.2.1,u.2.1];exact (singleX pos pr i).symm

      have yy : Y g i=3 ↔ y a r i := by
        rw [G.bitY3,xx,v.2.2.2,u.2.2.1]
        simp only [Nat.not_le.mpr lt,false_and,or_false]
        exact (singleY pos pr i).symm
      have zz : Z g i=3 ↔ z a r i := by
        rw [G.bitZ3,yy,u.2.2.2,t.1]
        simp only [Nat.not_le.mpr lt,false_and,or_false]
        exact (singleZ pos pr i).symm
      refine ⟨xx,yy,zz,?_⟩
      rw [G.bitW3,zz,t.2.1]
      simp only [Nat.not_le.mpr lt,false_and,or_false]
      exact (singleW pos pr i).symm
  simpa [x,y,z,w,show a≠1 by omega,show ¬r<a by omega,Nat.max_eq_right (by omega : a≤r+1),
    Nat.succ_le_iff] using calc0 i lt

theorem loaded (D : Mixed11 S g a r b) (pa : 2≤a) (ar : a≤r) (i) (lt : i<b)
    (m : i%(a+r+1)=r-a) : W g i=4 := by
  let J := a+r+1
  have G := gameOf D
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases front : i<J
    · rw [Nat.mod_eq_of_lt front] at m
      exact (D.head (i:=i) (by omega)).2.2
    have big : J≤i := by omega
    have reg : i%J=r-a := m
    have t : (i-r)%J=r+1 := by
      have := Schedule.step (by unfold J;omega : r<J) i
      have := Nat.mod_lt (i-r) (show 0<J by unfold J;omega)
      unfold J at *;omega
    have prev : (i-r-1-a)%J=r-a := by
      rw [Nat.sub_sub,Nat.sub_sub,show r+(1+a)=J by unfold J;omega,←Nat.mod_eq_sub_mod big]
      exact reg
    have w := ih (i-r-1-a) (by omega) (by omega) prev
    have y : Y g (i-r-1)≠4 := by
      rw [Ne,G.bitY4];unfold J at *;omega
    have ph : (i-r-a)%J=r+1-a := by
      have := Schedule.step (by unfold J;omega : a<J) (i-r)
      have := Nat.mod_lt (i-r-a) (show 0<J by unfold J;omega)
      unfold J at *;omega
    have f := eastPre D pa ar (i-r) (by omega)
    have z := (eastPre D pa ar (i-r-a) (by omega)).2.2.1.mpr (by unfold J at *;omega)
    have nx : X g (i-r)≠3 := by
      have := f.1;unfold J at *;omega
    have x : X g (i-r)=4 := by rw [G.bitX4];omega
    have ny := (D.line (i-r)).2.2.2.2.1
    have nz := (D.four D.su (i:=i-r) (j:=i) (by unfold J at *;omega)).1
    have nw := (eastPre D pa ar i lt).2.2.2
    rw [G.bitW4];omega

theorem beforeZ (D : Mixed11 S g a r b) (pa : 2≤a) (ar : a≤r)
    (q : 0<i) (l : i+a-1<b) (z : Z g i=3) (v0 : Y g (i+a-1)=4) : False := by
  have e := (eastPre D pa ar i (by omega)).2.2.1.mp z
  have neq : W g (i-1)≠4 :=
    fun w => (D.nine D.ha (i:=i-1) (j:=i+a-1) (by omega)).2 (w.trans v0.symm)
  by_cases f : i<a+r+1
  · rw [Nat.mod_eq_of_lt f] at e;exact neq (D.head (i:=i-1) (by omega)).2.2
  have p := Schedule.step (show 1<a+r+1 by omega) i
  have t := Nat.mod_lt (i-1) (show 0<a+r+1 by omega)
  by_cases o : (i-1)%(a+r+1)=r-a
  · exact neq (loaded D pa ar (i-1) (by omega) o)
  have y := (eastPre D pa ar (i+a-1) (by omega : i+a-1<b)).2.1
  have u := Schedule.step (show a<a+r+1 by omega) (i+a-1)
  have v := Nat.mod_lt (i+a-1) (show 0<a+r+1 by omega)
  rw [show i+a-1-a=i-1 by omega] at u
  omega

theorem eastShort (D : Mixed11 S g a r b) (pa : 2≤a) (ar : a≤r)
    (p : Pure g (13*(b+1))) : b+1=a+r := by
  obtain ⟨lo,_,_,_,_,m⟩ := FifthMask.mark D (t:=b+1) (by omega) p
  rw [Nat.add_sub_cancel,Nat.sub_self] at m
  have z := (D.head D.hr).2.1
  have y : Y g (b-r)=4 := by omega
  by_cases l : b+1=a+r
  · exact l
  have n := (D.four D.su (i:=b-r+1) (j:=b+1+0) (by omega)).1
  unfold Z at n z
  rw [Nat.add_zero,Nat.mul_add,Nat.add_assoc,Nat.add_comm (13*(b+1)),p.2] at n
  have u : X g (b-r+1)≠3 := fun h => n (h.trans z.symm)
  have t := (gameOf D).bitX3 (b-r+1)
  rw [Nat.add_sub_cancel] at t
  have w : Z g (b-r+1-a)=3 := by omega
  exact False.elim (beforeZ D pa ar (by omega) (by omega) w (by rwa [show b-r+1-a+a-1=b-r by omega]))

theorem allShort (D : Game S g a r b) : Pure g (13*(b+1)) ↔
    b+1=a+r ∨ r<a ∧ b%(a+r+1)=a+r-1 := by
  refine ⟨fun p => ?_,fun h => (shortSpec D h).1⟩
  have f := D.mixed p
  by_cases ra : r<a
  · exact .inr ⟨ra,(FifthMask.shortIff f ra).mp p⟩
  have := D.pa
  by_cases small : a=1
  · subst a;have := unitA f;omega
  exact .inl (eastShort f (by omega) (by omega) p)
end Dly
