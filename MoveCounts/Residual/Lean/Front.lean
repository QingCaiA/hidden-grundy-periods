import Rightward
namespace ZSix
open PureGame PureGame.Rigidity Delay Seven Oct
set_option maxHeartbeats 2200000
variable {S : Nat → Prop} {g : Nat → Nat} {a b r v i j d : Nat}

namespace PlusTwo
variable (D : PlusTwo S g a r b v)
include D

theorem earlyWord (hi : i<r) :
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
    have h : t=v := by rcases u with u|u|u|u <;> first | contradiction | omega
    subst t
    obtain ⟨hx,hy⟩ := live_conflict (D.safe _ st) xy eq
    let j := x/13;let k := y/13
    have ex : 13*j+x%13=x := Nat.div_add_mod x 13
    have ey : 13*k+y%13=y := Nat.div_add_mod y 13
    have edge : 13*j+x%13+v=13*k+y%13 := by omega
    have val : Flip.g a (13*j+x%13)=Flip.g a (13*k+y%13) := by rwa [ex,ey]
    have l := early D.toBoard pa st hx hy edge val (fun m hm => pre _ (by omega))
    rw [read _ _ _ hx,read _ _ _ hy,start l] at val
    obtain ⟨z,_,_,_,lead⟩ := D.lead.2
    obtain ⟨s,t⟩ := lead j l
    have tag := D.tag
    unfold Live at hx hy
    have ek : k=j+(v/13+1) := by omega
    rw [←ek] at s t
    have bit := bits a k
    have bad : (v%13=9 ∧ phase a k=3) ∨ (v%13=11 ∧ phase a k=4) := by
      split at val <;> split at val <;> omega
    rcases bad with ⟨m,w⟩|⟨m,w⟩
    · have := s m w;omega
    have := t m w;omega
  unfold X Y Z W
  rw [agree _ (by omega),agree (13*i+8) (by omega),
      agree (13*i+10) (by omega),agree (13*i+12) (by omega)]
  rw [read _ _ _ (by unfold Live;decide),read _ i 8 (by unfold Live;decide),
    read _ i 10 (by unfold Live;decide),read _ i 12 (by unfold Live;decide)]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem forced (hi : i<b) (x : X g i=4) : a≤i ∧ Z g (i-a)=3 := by
  have h := D.getX (i:=i) (Nat.le_refl 3) (by omega)
  omega

theorem xcap (hi : i<b) : X g i=3 ∨ X g i=4 := by
  have := D.line i
  by_cases h : X g i≤4
  · omega
  have := D.getX (i:=i) (Nat.le_refl 3) (by omega)
  have := D.getX (i:=i) (k:=4) (by decide) (by omega)
  omega

theorem zcap (hi : i<b) : Z g i=3 ∨ Z g i=4 := by
  have := D.line i
  by_cases h : Z g i≤4
  · omega
  have t := D.getZ (i:=i) (Nat.le_refl 3) (by omega)
  have u := D.getZ (i:=i) (k:=4) (by decide) (by omega)
  have e : r≤i := by omega
  have := D.right D.su (i:=i-r) (j:=i) (by omega)
  have := D.line (i-r)
  have := D.xcap (i:=i-r) (by omega)
  omega

theorem together (hi : i<b) (x : X g i=4) (z : Z g i≠3) : Y g i=3 := by
  have := D.line i
  obtain ⟨_,f⟩ := D.forced hi x
  have := D.line (i-a)
  by_cases k : Y g i=3
  · exact k
  have := D.getY (i:=i) (Nat.le_refl 3) (by omega)
  have := D.getZ (i:=i) (Nat.le_refl 3) (by omega)
  have := D.line (i-r)
  omega

theorem firstWindow (tag : v=13*b-4) (hi : i<b) (low : b≤i+a) :
    X g i=3 ∨ Z g i=3 := by
  have := D.hb
  by_cases h : Z g i=3
  · exact .inr h
  rcases D.xcap hi with k|k
  · exact .inl k
  have thin' := thin D.ps D.ha.1 (by omega)
  exact False.elim (forbidSecond (b:=b) (d:=b-i) D.toBoard D.ha thin'
    (tag ▸ D.sv) (by omega) (by omega) (by omega) k (D.together hi k h))

end PlusTwo
end ZSix
