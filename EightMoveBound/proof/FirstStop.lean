import FirstRepeat
namespace FirstMask
open PureGame Delay Seven ZSix Residual
set_option maxHeartbeats 3000000
variable {S : Nat → Prop} {g : Nat → Nat} {a r b i j : Nat}

namespace Long
variable (D : Long S g a r b)
include D

theorem clone (n i : Nat) : (y g (n*(b+a+2*r)+i) ↔ y g i) ∧
    (z g (n*(b+a+2*r)+i) ↔ z g i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul,Nat.add_right_comm]
    have k := D.repeatYZ (n*(b+a+2*r)+i)
    exact ⟨k.1.trans ih.1,k.2.trans ih.2⟩

theorem highY (lt : i<a) (h : phase a (i+r)=4) : Y g (i+r)=5 := by
  have big := D.big;have ar := D.ar;have pa := D.ha.1
  have u := D.earlyWord (i:=i) (by omega)
  rw [start lt] at u
  have t := D.initialX (i:=i+r) (by omega) (by omega)
  have k := D.line (i+r)
  have v := D.right D.su (i:=i) rfl
  have f := D.earlyWord (i:=i+r-a) (by omega)
  have w := D.getY (i:=i+r) (k:=5) (by decide)
  rw [Nat.add_sub_cancel] at w
  have := bits a (i+r-a)
  omega

theorem impossible : False := by
  have big := D.big;have ar := D.ar;have pa := D.ha.1
  obtain ⟨i,lt,eq,_,_⟩ := D.lead.2
  have ph := eq (by omega)
  rw [show (13*r+2)/13=r by omega] at ph
  have init := D.highY lt ph
  have t := D.earlyWord (i:=i) (by omega)
  rw [start lt] at t
  have zz : z g (i+r) := (D.stepR (by omega)).mpr t.1
  have z2 : z g (2*(a+r)+i+r) := by
    have m := D.twice (i:=i+r) (by omega)
    rw [show 2*(a+r)+i+r=i+r+2*(a+r) by omega]
    exact m.2.trans zz
  have y0 : y g (i+a+r) := by
    have v := D.anti (i:=i) (by omega)
    have k := D.parityY (i:=i+a+r) (by omega)
    exact k.mpr (by omega)
  obtain ⟨p,hp⟩ := D.cycle
  let Q := b+a+2*r
  let n := (2*p-1)*Q
  have pp := hp.1
  have lo : Q≤n := Nat.le_mul_of_pos_left _ (by omega : 0<2*p-1)
  let j := n+(i+a+r)
  have jb : b≤j := by unfold j n Q at *;omega
  have h1 : z g (j-a) := by
    rw [show j-a=n+(i+r) by unfold j;omega]
    exact (D.clone (2*p-1) _).2.mpr zz
  have h2 : z g (j-b) := by
    have e : n=(2*p-2)*Q+Q := by
      unfold n
      rw [←Nat.succ_mul,show (2*p-2).succ=2*p-1 by omega]
    rw [show j-b=(2*p-2)*Q+(2*(a+r)+i+r) by unfold j;rw [e];unfold Q;omega]
    exact (D.clone (2*p-2) _).2.mpr z2
  have h3 : y g j := (D.clone (2*p-1) _).1.mpr y0
  have v := D.setZ j jb h1 h2 h3
  let k := n+(2*(a+r)+(i+r-a))
  have h4 : Z g k=3 := by
    apply (D.clone (2*p-1) (2*(a+r)+(i+r-a))).2.mpr
    have h := D.twice (i:=i+r-a) (by omega)
    rw [Nat.add_comm] 
    have f := D.earlyWord (i:=i+r-a) (by omega)
    have m := swap pa (i+r-a)
    rw [show i+r-a+a=i+r by omega] at m
    unfold z
    omega
  have right := (D.right D.su (i:=j+r) (j:=k) (by unfold j k;omega)).2.2
  have w : W g k=5 := by
    have f := D.line k
    have q := D.getW (i:=k) (k:=5) (by decide)
    rw [show k-r=j+r by unfold j k;omega] at q
    omega
  have ne := (D.back (i:=k) (j:=n+Q+(i+r)) (by unfold k Q;omega)).2
  have cp : Y g (n+Q+(i+r))=5 := by
    have hq : n+Q=p*(2*Q) := by
      unfold n
      rw [←Nat.succ_mul,show (2*p-1).succ=2*p by omega,Nat.mul_comm 2 p,Nat.mul_assoc]
    unfold Y
    rw [hq,Nat.mul_add,Nat.add_assoc,Nat.add_comm,←Nat.mul_assoc,Nat.mul_comm 13 p,Nat.mul_assoc,
      times (show From g p 0 from fun i _ => hp.2 i) (13*(2*Q)) (13*(i+r)+8) (by omega)]
    exact init
  exact ne (w.trans cp.symm)
end Long

theorem noOne (h : OneLeft S g) : False := by
  obtain ⟨a,r,b,D,ar,ne,m,_⟩ := h
  have eq := locate D ar m
  have big : 3*(a+r)≤b := by
    have l : 2*(a+r)≤b := by
      by_cases t : b<2*(a+r)
      · rw [Nat.mod_eq_of_lt t] at eq;omega
      omega
    have w := Nat.mod_add_div b (2*(a+r))
    have k : 1≤b/(2*(a+r)) := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    have := Nat.le_mul_of_pos_right (2*(a+r)) k
    omega
  exact Long.impossible (S:=S) (g:=g) (a:=a) (r:=r) (b:=b) ⟨D,ar,big,eq⟩

theorem alignment (D : Row S g a r b) : b=a+r := by
  by_cases e : b=a+r
  · exact e
  have ar : a<r := Nat.lt_of_not_ge (fun t => e (D.one t))
  have t : b%(2*(a+r))≠a := by
    intro f
    have := D.hb
    have l : 2*(a+r)≤b := by
      by_cases w : b<2*(a+r)
      · rw [Nat.mod_eq_of_lt w] at f;omega
      omega
    exact D.inert l (.inr ⟨rfl,f⟩)
  exact False.elim (noOne ⟨a,r,b,D,ar,e,t,fun _ l k => D.firstWindow rfl l k⟩)

theorem exactOne (D : Row S g a r b) : b=a+r ∧ Spec g (13*(2*a+3*r)) 0 := by
  have e := alignment D
  have no : ¬2*a ∣ r := fun r0 => D.lead.1 (.inr (.inl ⟨r,.inl rfl,r0⟩))
  have R : Aligned8.rule S a r := ⟨D.ha.1,D.hr,by rw [←e];exact D.ps⟩
  have h := (Aligned8.formula R D.mex).2
  rw [ite_eq_right no] at h
  exact ⟨e,h⟩
end FirstMask
