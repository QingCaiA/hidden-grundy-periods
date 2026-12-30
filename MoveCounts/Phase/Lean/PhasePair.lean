import DelayFront
import Second
namespace ZSix
open PureGame PureGame.Rigidity Delay Seven Oct
set_option maxHeartbeats 2200000
variable {S : Nat → Prop} {g : Nat → Nat} {a b r v i j d : Nat}

namespace PlusTwo
variable (D : PlusTwo S g a r b v)
include D

theorem twice (hi : i+2*(a+r)<b) :
    X g (i+2*(a+r))=X g i ∧ Z g (i+2*(a+r))=Z g i := by
  have := D.anti (i:=i) (by omega)
  have := D.anti (i:=i+a+r) (by omega)
  rw [show i+2*(a+r)=i+a+r+a+r by omega]
  omega

theorem reduceMod (hi : i<b) :
    X g i=X g (i%(2*(a+r))) ∧ Z g i=Z g (i%(2*(a+r))) := by
  have := D.hr
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases l : i<2*(a+r)
    · rw [Nat.mod_eq_of_lt l];simp
    let k := i-2*(a+r)
    have e : k+2*(a+r)=i := by unfold k;omega
    have h := D.twice (i:=k) (by omega)
    rw [e] at h
    have m := ih k (by omega) (by omega)
    rw [show i%(2*(a+r))=k%(2*(a+r)) by conv => lhs;rw [←e,Nat.add_mod_right]]
    exact ⟨h.1.trans m.1,h.2.trans m.2⟩

theorem block (hi : i<b) (l : i<a+r) :
    X g i=phase a i ∧ Z g i=(if i<r then phase a i else 3) := by
  refine ⟨D.initialX hi l,?_⟩
  split
  · exact (D.earlyWord (by omega : i<r)).2.2.1
  have k := D.shifted (i:=i-r) (by omega)
  rw [Nat.sub_add_cancel (by omega : r≤i)] at k
  exact k.trans (before D.toBoard D.ha (i:=i-r) (by omega)).1

theorem mismatch (hi : i<b) (hx : X g i=3) (hz : Z g i=4) :
    a+2*r≤i%(2*(a+r)) ∧ phase a (i%(2*(a+r))-(a+r))=4 := by
  let m := i%(2*(a+r))
  have l : m<b := Nat.lt_of_le_of_lt (Nat.mod_le i _) hi
  have pa := D.ha.1
  have mt : m<2*(a+r) := Nat.mod_lt _ (by omega)
  have x : X g m=3 := (D.reduceMod hi).1.symm.trans hx
  have z : Z g m=4 := (D.reduceMod hi).2.symm.trans hz
  by_cases t : m<a+r
  · have f := D.block l t
    split at f <;> omega
  have s := D.anti (i:=m-(a+r)) (by omega)
  rw [show m-(a+r)+a+r=m by omega] at s
  have f := D.block (i:=m-(a+r)) (by omega) (by omega)
  change a+2*r≤m ∧ phase a (m-(a+r))=4
  split at f <;> omega

theorem hit (d : Nat) (p : 0<d) (da : d≤a) (dr : d≤r) (ph : phase a (r-d)=3) :
    ∃ i, 4<Z g i := by
  obtain ⟨i,h⟩ := D.wrap d
  have t := before D.toBoard D.ha (i:=a-d) (by omega)
  have f := D.earlyWord (i:=r-d) (by omega)
  rw [ph] at f
  have z3 : Z g i≠3 := fun e => h _ 10 (13*(a-d)+6) D.ha.2.1 (by omega) (e.trans t.1.symm)
  have z4 : Z g i≠4 := fun e => h _ 10 (13*(r-d)+12) D.su (by omega) (e.trans f.2.2.2.symm)
  have := D.line i
  exact ⟨i,by omega⟩

theorem mustBreak : ∃ i, 4<Z g i := by
  obtain ⟨i,lo,ph,_,_⟩ := D.lead.2
  have e := ph (by omega)
  rw [show (13*r+2)/13=r by omega] at e
  have l : a≤i+r := Nat.le_of_not_lt (fun h => by have := start h;omega)
  have k := swap D.ha.1 (r-(a-i))
  rw [show r-(a-i)+a=i+r by omega] at k
  have := bits a (r-(a-i))
  exact D.hit (a-i) (by omega) (by omega) (by omega) (by omega)

theorem endX (tag : v=13*b-2) (hi : i<b) (low : b≤i+a) (hx : X g i=3) : Z g i=4 := by
  have := D.hb
  rcases D.zcap hi with z|z
  · have t := thin D.ps D.ha.1 (by omega)
    exact False.elim (forbidLeft (b:=b) (d:=b-i) D.toBoard D.ha t
      (tag ▸ D.sv) (by omega) (by omega) (by omega) (by omega) (D.matchLow hi hx z) z)
  exact z

theorem tail (tag : v=13*b-2) (nb : ¬Band g a b) :
    ∃ c, c<a ∧ c<r ∧ (b+c)%(2*(a+r))=0 := by
  have pa := D.ha.1
  have no : ∃ i, i<b ∧ b≤i+a ∧ X g i=3 := by
    apply Classical.byContradiction
    intro h
    exact nb fun i l k => (D.xcap l).resolve_left (fun e => h ⟨i,l,k,e⟩)
  obtain ⟨i,hi,lo,hx⟩ := no
  obtain ⟨low,high⟩ := D.mismatch hi hx (D.endX tag hi lo hx)
  have big : a≤i%(2*(a+r))-(a+r) := by
    apply Nat.le_of_not_gt
    intro e
    have := start e;omega
  let T := 2*(a+r)
  let n := i-i%T+T
  have le := Nat.mod_le i T
  have st := Nat.mod_lt i (show 0<T by unfold T;omega)
  have mn : n%T=0 := by
    unfold n
    have e := Nat.mod_add_div i T
    rw [show i-i%T=T*(i/T) by omega,Nat.add_mod_right,Nat.mul_mod_right]
  have l : b≤n := by
    by_cases h : n<b
    · have t := D.reduceMod h
      change X g n=X g (n%T) ∧ Z g n=Z g (n%T) at t
      rw [mn] at t
      have e := D.earlyWord D.hr
      rw [start pa] at e
      have w := D.endX tag h (by unfold n;omega) (t.1.trans e.1)
      exact False.elim ((show (4:Nat)≠3 by decide) (w.symm.trans (t.2.trans e.2.2.1)))
    omega
  exact ⟨n-b,by unfold n T at *;omega,by unfold n T at *;omega,by rw [Nat.add_sub_of_le l];exact mn⟩
end PlusTwo
end ZSix
