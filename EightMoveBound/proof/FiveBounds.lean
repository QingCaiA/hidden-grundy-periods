import CutTwo
namespace FifthMask
open PureGame Delay Seven ZSix
set_option maxHeartbeats 3000000
variable {S : Nat → Prop} {g : Nat → Nat} {a r b p t d : Nat}
variable (D : Mixed11 S g a r b)
include D

theorem mark (pt : 0<t) (pu : Pure g (13*t)) :
    a+r≤t ∧ b<t ∧ 4<Y g (t-1) ∧ 4<Z g (t-1) ∧ 4<W g (t-1) ∧
    ((Y g (t-1-r)=3 ∧ Z g (t-1-b)=4) ∨ (Y g (t-1-r)=4 ∧ Z g (t-1-b)=3)) := by
  have pa := D.ha.1;have pr := D.hr
  have cp (i c : Nat) : g (13*(t+i)+c)=g (13*i+c) := by
    rw [Nat.mul_add,Nat.add_assoc,Nat.add_comm,pu.2]
  have z3 := (D.head (i:=0) pr).2.1
  have xy := before D.toBoard D.ha (i:=0) pa
  have s := D.nine D.ha (i:=t-1) (j:=t+(a-1)) (by omega)
  have v := D.left D.short (by decide) (i:=t-1) (j:=t+0) (by omega)
  have u := D.four D.su (i:=t-1) (j:=t+(r-1)) (by omega)
  unfold X Y Z W at s v u
  rw [cp,cp] at s;rw [cp,cp,cp] at v;rw [cp,cp] at u
  have pos : 4<Y g (t-1) ∧ 4<Z g (t-1) ∧ 4<W g (t-1) := by
    have e := before D.toBoard D.ha (i:=a-1) (by omega)
    have h := D.head (i:=r-1) (by omega)
    have f := D.line (t-1)
    unfold Y Z W X at *
    omega
  have src := D.getW (i:=t-1) (Nat.le_refl 3) (by omega)
  have src' := D.getW (i:=t-1) (k:=4) (by decide) (by omega)
  have rt : r<t := by omega
  have al : a+r≤t := by
    by_cases l : t-r<a
    · have first : X g (t-r)=3 := (before D.toBoard D.ha l).1
      have e := (D.four D.su (i:=t-r) (j:=t+0) (by omega)).1
      unfold Z at e;rw [cp] at e
      exact False.elim (e (first.trans z3.symm))
    omega
  exact ⟨al,by omega,pos.1,pos.2.1,pos.2.2,by omega⟩

theorem bound (pu : Pure g p) : 13*(a+r)≤p ∧ 13*(b+1)≤p := by
  have marker (c) (hc : Live (c%13)) : Live ((c+p)%13) := by
    apply (D.high _).mp
    rw [pu.2]
    exact (D.high _).mpr hc
  have s := marker 6 (by unfold Live;decide)
  have t := marker 8 (by unfold Live;decide)
  have u := marker 10 (by unfold Live;decide)
  have k := marker 12 (by unfold Live;decide)
  have mod : p%13=0 := by unfold Live at *;omega
  have pp := pu.1
  have e : 13*(p/13)=p := by omega
  have m := mark D (t:=p/13) (by omega) (by rwa [e])
  omega

theorem exactOf (pu : Pure g p) (size : p≤13*(a+r+b+1)) (neq : p≠26*(a+r) ∨ b+1≠a+r) :
    Spec g p 0 := by
  apply spec_zero pu
  refine ⟨asTail pu,?_⟩
  rintro t ⟨pt,N,rep⟩
  have e := pull (show From g p 0 from fun i _ => pu.2 i) pu.1 (show From g t N from rep)
  have u : Pure g t := ⟨pt,fun i => e _ (by omega)⟩
  by_cases l : p≤t
  · exact l
  have h : Pure g (p-t) := by
    refine ⟨by omega,fun i => ?_⟩
    rw [←u.2 (i+(p-t)),show i+(p-t)+t=i+p by omega,pu.2]
  have := bound D u;have := bound D h;omega

theorem shortIff (ra : r<a) :
    Pure g (13*(b+1)) ↔ b%(a+r+1)=a+r-1 := by
  have pr := D.hr
  constructor
  · intro pu
    obtain ⟨lo,_,_,_,_,v⟩ := mark D (t:=b+1) (by omega) pu
    rw [Nat.add_sub_cancel,Nat.sub_self] at v
    have := (D.head pr).2.1
    have h4 : Y g (b-r)=4 := by omega
    have f := D.bitsBefore ra (i:=b-r) (by omega)
    dsimp only at f
    let m := b%(a+r+1)
    have ml : m<a+r+1 := Nat.mod_lt _ (by omega)
    have le : m≤b := Nat.mod_le _ _
    have u := Schedule.step (by omega : r<a+r+1) b
    have w := Nat.mod_lt (b-r) (by omega : 0<a+r+1)
    change m=a+r-1
    by_cases h : m=0 ∨ a+r-1≤m
    · unfold m at *;omega
    let j := min m (a-1)
    have ls : 1≤j ∧ j<a ∧ j≤m ∧ m-j<r := by unfold j;omega
    have k := Schedule.step (by omega : j<a+r+1) b
    have l := Nat.mod_lt (b-j) (by omega : 0<a+r+1)
    have z0 := D.bitsBefore ra (i:=b-j) (by omega)
    dsimp only at z0
    have q : Z g (b-j)=3 := z0.2.2.1.mpr (by unfold m at *;omega)
    have x := (D.nine D.ha (i:=b-j) (j:=b+1+(a-1-j)) (by omega)).1
    have i0 : X g (a-1-j)=3 := (before D.toBoard D.ha (by omega)).1
    unfold X at x i0
    rw [Nat.mul_add,Nat.add_assoc,Nat.add_comm,pu.2] at x
    exact False.elim (x (q.trans i0.symm))
  exact D.congruent ra

theorem block (pd : 0<d) (dr : d≤r) (db : d+a≤b) :
    ¬(Z g (b-d-1)=3 ∧ W g (b-d-a)=3) := by
  rintro ⟨z,w⟩
  have pa := D.ha.1
  obtain ⟨p,hp⟩ := D.cycle
  let n := p*(b+a+r)
  have big : b+a+r≤n := Nat.le_mul_of_pos_left _ hp.1
  have cp (i c : Nat) : g (13*(n+i)+c)=g (13*i+c) := by
    unfold n
    rw [Nat.mul_add,←Nat.mul_assoc,Nat.mul_comm 13 p,Nat.mul_assoc,Nat.add_assoc,Nat.add_comm]
    exact times (show From g p 0 from fun i _ => hp.2 i) _ _ (by omega)
  have u := (D.four D.su (i:=n-d) (j:=n+(r-d)) (by omega)).1
  have v := (D.right D.sv (i:=n-d-1) (j:=n+(b-d-1)) (by omega)).2.1
  have t := (D.right D.sv (i:=n-d-a) (j:=n+(b-d-a)) (by omega)).2.2
  unfold Z at u v;unfold W at t
  rw [cp] at u v t
  have h := (D.head (i:=r-d) (by omega)).2.1
  have x := (D.line (n-d)).1
  have e := D.getX (i:=n-d) (Nat.le_refl 3)
  unfold X Y Z W at *
  omega

theorem gap (ra : r<a) (lo : a+r+1≤b) (ne : b%(a+r+1)≠a+r-1) :
    b%(a+r+1)≤1 ∨ 2*r+1≤b%(a+r+1) := by
  have pr := D.hr
  let m := b%(a+r+1)
  have ml : m<a+r+1 := Nat.mod_lt _ (by omega)
  change m≠a+r-1 at ne
  by_cases ok : m≤1 ∨ 2*r+1≤m
  · exact ok
  let d := min r (m-1)
  have dl : 0<d ∧ d≤r ∧ d<m ∧ m-d≤r := by unfold d;omega
  by_cases s : m-d+1<a
  · have l := D.bitsBefore ra (i:=b-d-1) (by omega)
    have h := D.bitsBefore ra (i:=b-d-a) (by omega)
    dsimp only at l h
    have u := Schedule.step (by omega : d+1<a+r+1) b
    have v := Schedule.step (by omega : d+a<a+r+1) b
    have x := Nat.mod_lt (b-(d+1)) (by omega : 0<a+r+1)
    have y := Nat.mod_lt (b-(d+a)) (by omega : 0<a+r+1)
    apply False.elim
    apply block D (d:=d) dl.1 dl.2.1 (by omega)
    simp only [Nat.sub_sub] at l h ⊢
    exact ⟨l.2.2.1.mpr (by unfold m at *;omega),h.2.2.2.1.mpr (by unfold m at *;omega)⟩
  have cut := D.gapMod ra
  unfold d m at *
  omega
end FifthMask
