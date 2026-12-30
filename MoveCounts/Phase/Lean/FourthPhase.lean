import FourthStart
namespace ZSix.Plus
open PureGame PureGame.Rigidity Delay Seven Oct
set_option maxHeartbeats 1800000
variable {S : Nat → Prop} {g : Nat → Nat} {a b r i j : Nat}
variable (D : Fourth S g a r b)
include D

theorem shortWord (hi : i<r) :
    X g i=phase a i ∧ Y g i=7-phase a i ∧
    Z g i=phase a i ∧ W g i=7-phase a i := by
  have pa := D.ha.1;have ab := D.hb
  have agree (n) (hn : n<13*r) : g n=Flip.g a n := by
    by_cases e : g n=Flip.g a n
    · exact e
    obtain ⟨x,y,t,st,xy,nt,dt,eq,pre⟩ :=
      first D.toBoard D.ha (fun s sm => (D.ps s).mpr (.inl sm)) (fun f => e (congrFun f n))
    have lt : y≤n := Nat.le_of_not_gt fun l => e (pre _ l)
    have u := (D.ps t).mp st
    have h : t=13*b-2 := by rcases u with u|u|u|u <;> first | contradiction | omega
    have fits : Fits a t := .inr (.inl ⟨b,.inr (by omega),
      (phaseShift pa).mp (D.shiftB (by omega))⟩)
    exact False.elim (cleanAll pa ((arithmetic pa (D.safe t st)).mpr fits) x (by rwa [xy]))
  unfold X Y Z W
  rw [agree _ (by omega),agree (13*i+8) (by omega),
      agree (13*i+10) (by omega),agree (13*i+12) (by omega)]
  rw [read _ _ _ (by unfold Live;decide),read _ i 8 (by unfold Live;decide),
    read _ i 10 (by unfold Live;decide),read _ i 12 (by unfold Live;decide)]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem xbit (hi : i<a+r) (ph : phase a i=3) : X g i=3 ∧ Y g i=4 := by
  have pa := D.ha.1;have ab := D.hb
  by_cases lt : i<a
  · exact ⟨(before D.toBoard D.ha lt).1,(before D.toBoard D.ha lt).2.1⟩
  have e := swap pa (i-a)
  rw [Nat.sub_add_cancel (by omega : a≤i)] at e
  have := bits a (i-a)
  have st := D.shortWord (i:=i-a) (by omega)
  by_cases l : i<b+a
  · have k := D.extend (i:=i-a) (by omega)
    rw [Nat.sub_add_cancel (by omega : a≤i)] at k
    omega
  have k := D.shortWord (i:=i-b) (by omega)
  have f := D.shiftB (by omega) (i-b)
  rw [Nat.sub_add_cancel (by omega : b≤i)] at f
  have := D.line i
  have x : X g i=3 := by
    by_cases h : X g i=3
    · exact h
    have := D.xsrc (i:=i) (by omega)
    omega
  by_cases h : Y g i≤4
  · omega
  have := D.ysrc (i:=i) (by omega)
  omega

theorem zone (hi : i<a+r) (ph : phase a i=4) : Z g i=4 := by
  have pa := D.ha.1;have ab := D.hb
  have lo : a≤i := Nat.le_of_not_lt (fun h => by have := start h;omega)
  have e := swap pa (i-a)
  rw [Nat.sub_add_cancel lo] at e
  have := bits a (i-a)
  have st := D.shortWord (i:=i-a) (by omega)
  have l : b≤i → b≤r := by
    intro t
    by_cases h : i-a<b
    · have := D.gap h (by omega);omega
    omega
  have t := D.line i
  have ne := D.nine D.ha (i:=i-a) (j:=i) (by omega)
  have back : b≤i → Y g (i-b)=3 ∧ Z g (i-b)=4 ∧ W g (i-b)=3 := by
    intro m
    have k := D.shortWord (i:=i-b) (by omega)
    have f := D.shiftB (l m) (i-b)
    rw [Nat.sub_add_cancel m] at f
    omega
  have y : Y g i=3 := by
    by_cases h : Y g i=3
    · exact h
    obtain ⟨j,c,s,ss,lv,eq,val⟩ := D.reach (i:=i) (r:=8) (by decide) (Nat.le_refl 3) (show 3<Y g i by omega)
    have u := (D.ps s).mp ss
    simp [ten] at u
    unfold Live at lv
    have h' : (c=6 ∧ j=i) ∨ (c=12 ∧ j=i-a) ∨ (c=10 ∧ j=i-b ∧ b≤i) := by omega
    rcases h' with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl,k⟩
    · apply False.elim;apply ne.1;rw [st.2.2.1];exact Eq.trans (by omega : _ = 3) val.symm
    · change W g (i-a)=3 at val;omega
    have := (back k).2.1
    change Z g (i-b)=3 at val;omega
  by_cases h : Z g i≤4
  · omega
  obtain ⟨j,c,s,ss,lv,eq,val⟩ := D.reach (i:=i) (r:=10) (by decide) (show 3≤4 by decide) (show 4<Z g i by omega)
  have u := (D.ps s).mp ss
  simp [ten] at u
  unfold Live at lv
  have h' : (c=8 ∧ j=i) ∨ (c=6 ∧ j=i-r ∧ r≤i) ∨ (c=12 ∧ j=i-b ∧ b≤i) := by omega
  rcases h' with ⟨rfl,rfl⟩|⟨rfl,rfl,k⟩|⟨rfl,rfl,k⟩
  · exact False.elim ((show (4:Nat)≠3 by decide) (val.symm.trans y))
  · have : X g (i-r)=3 := (before D.toBoard D.ha (by omega)).1
    change X g (i-r)=4 at val;omega
  have := (back k).2.2
  change W g (i-b)=4 at val;omega
end ZSix.Plus
