import CarryOne
namespace ZSix
open PureGame PureGame.Rigidity Delay Seven Oct
set_option maxHeartbeats 2200000
variable {S : Nat → Prop} {g : Nat → Nat} {a b r v i j d : Nat}

namespace PlusTwo
variable (D : PlusTwo S g a r b (13*b-4))
include D

theorem setZ (j) (_lo : b≤j) (t : Z g (j-a)=3) (u : Z g (j-b)=3) (v : Y g j=3) :
    Z g (j+r)=4 := by
  have ab := D.hb
  have := D.line j
  have := D.getX (i:=j) (k:=4) (by decide)
  have q := D.right D.su (i:=j) rfl
  have := D.line (j+r)
  have z := D.getZ (i:=j+r) (k:=4) (by decide)
  rw [Nat.add_sub_cancel] at z
  omega

theorem same3 (ra : r≤a) (n i : Nat) :
    (Z g (n*(b+a+2*r)+i)=3 ↔ Z g i=3) ∧ (Y g (n*(b+a+2*r)+i)=3 ↔ Y g i=3) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul,Nat.add_right_comm]
    have := D.carry ra (n*(b+a+2*r)+i)
    exact ⟨this.2.2.1.trans ih.1,this.2.1.trans ih.2⟩

theorem pinned (ra : r≤a) : b%(2*(a+r))=a+r := by
  have pr := D.hr;have ab := D.hb
  have pos := D.place ra
  by_cases eq : b%(2*(a+r))=a+r
  · exact eq
  obtain ⟨p,hp⟩ := D.cycle
  let P := b+a+2*r
  let n := (p-1)*P
  have zn (i) (z : Z g i=3) : Z g (n+i)=3 := (D.same3 ra (p-1) i).1.mpr z
  have x : Z g a=3 := by
    have f := D.baseProfile ra ab
    apply f.2.2.1.mpr
    unfold Stripe.z;rw [Nat.mod_eq_of_lt (by omega : a<2*(a+r))];omega
  have u : Z g b=3 := by
    have t := D.stage ra 0 (by omega)
    rw [Nat.add_zero] at t
    unfold widthLast at t;omega
  have y : Y g (b+a)=3 := by
    have t := D.stage ra a (by omega)
    unfold widthLast at t
    omega
  have s := (D.same3 ra (p-1) (b+a)).2.mpr y
  have z := D.setZ (n+(b+a)) (by omega)
    (by rw [show n+(b+a)-a=n+b by omega];exact zn b u)
    (by rw [show n+(b+a)-b=n+a by omega];exact zn a x) s
  have ne := (D.right D.su (i:=n+(b+a)+r) (j:=n+P) (by unfold P;omega)).2.2
  have h : W g (n+P)=4 := by
    unfold W
    rw [show n+P=p*P by unfold n;rw [←Nat.succ_mul,show (p-1).succ=p by have := hp.1;omega],
      Nat.add_comm,←Nat.mul_assoc,Nat.mul_comm 13 p,Nat.mul_assoc,
      times (show From g p 0 from fun i _ => hp.2 i) (13*P) 12 (by omega)]
    have e := (D.earlyWord pr).2.2.2
    rw [start D.ha.1] at e
    exact e
  exact False.elim (ne (z.trans h.symm))

theorem startHigh (ra : r≤a) : Y g a=5 := by
  have pr := D.hr;have ab := D.hb
  have x := D.initialX ab (by omega)
  have e := swap D.ha.1 0
  rw [Nat.zero_add,start D.ha.1] at e
  have t := D.line a
  have f := D.right D.su (i:=a-r) (j:=a) (by omega)
  have low : X g (a-r)=3 := (before D.toBoard D.ha (by omega)).1
  have w := (D.earlyWord pr).2.2.2
  rw [start D.ha.1] at w
  have hi := D.getY (i:=a) (k:=5) (by decide)
  rw [Nat.sub_self] at hi
  omega

theorem one (ra : r≤a) : b=a+r := by
  have pr := D.hr;have ab := D.hb;have pa := D.ha.1
  have modb := D.pinned ra
  by_cases e : b<2*(a+r)
  · rwa [Nat.mod_eq_of_lt e] at modb
  have ge : 3*(a+r)≤b := by
    have u := Nat.mod_add_div b (2*(a+r))
    have l : 1≤b/(2*(a+r)) := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    have := Nat.le_mul_of_pos_right (2*(a+r)) l
    omega
  obtain ⟨p,hp⟩ := D.cycle
  let P := b+a+2*r
  let n := (p*2-1)*P
  have pp := hp.1
  have big : P≤n := Nat.le_mul_of_pos_left _ (by omega : 0<p*2-1)
  have z0 : Z g a=3 := (D.baseProfile ra ab).2.2.1.mpr (by
    unfold Stripe.z;rw [Nat.mod_eq_of_lt (by omega : a<2*(a+r))];omega)
  have z1 : Z g (2*(a+r)+a)=3 := by
    have u := D.twice (i:=a) (by omega)
    rw [Nat.add_comm] at u
    exact u.2.trans z0
  have z2 : Z g (2*(a+r))=3 := by
    have f := (D.baseProfile (i:=2*(a+r)) ra (by omega)).2.2.1
    apply f.mpr
    unfold Stripe.z;rw [Nat.mod_self];omega
  have y : Y g (2*a)=3 := by
    apply (D.baseProfile (i:=2*a) ra (by omega)).2.1.mpr
    unfold Stripe.y;rw [Nat.mod_eq_of_lt (by omega : 2*a<2*(a+r))];omega
  have z := D.setZ (n+2*a) (by unfold P at big;omega)
    (by rw [show n+2*a-a=n+a by omega];exact (D.same3 ra (p*2-1) a).1.mpr z0)
    (by rw [show n+2*a-b=(p*2-2)*P+(2*(a+r)+a) by
          have k : n=(p*2-2)*P+P := by unfold n;rw [←Nat.succ_mul,show (p*2-2).succ=p*2-1 by omega]
          unfold P at *;omega]
        exact (D.same3 ra (p*2-2) _).1.mpr z1)
    ((D.same3 ra (p*2-1) _).2.mpr y)
  let j := n+2*(a+r)
  have t : Z g j=3 := (D.same3 ra (p*2-1) _).1.mpr z2
  have u := (D.right D.su (i:=n+2*a+r) (j:=j) (by unfold j;omega)).2.2
  have w : W g j=5 := by
    have h := D.line j
    have m := D.getW (i:=j) (k:=5) (by decide)
    rw [show j-r=n+2*a+r by unfold j;omega] at m
    omega
  have ne := (D.back (i:=j) (j:=n+P+a) (by unfold j P;omega)).2
  have cp : Y g (n+P+a)=5 := by
    unfold Y
    rw [show n+P=p*(2*P) by unfold n;rw [←Nat.succ_mul,show (p*2-1).succ=p*2 by omega,Nat.mul_assoc],
      Nat.mul_add,Nat.add_assoc,Nat.add_comm,←Nat.mul_assoc,Nat.mul_comm 13 p,Nat.mul_assoc,
      times (show From g p 0 from fun i _ => hp.2 i) (13*(2*P)) (13*a+8) (by omega)]
    exact D.startHigh ra
  exact False.elim (ne (w.trans cp.symm))
end PlusTwo
end ZSix
