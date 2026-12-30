import Stripe
namespace ZSix
open PureGame PureGame.Rigidity Delay Seven Oct
set_option maxHeartbeats 1800000
variable {S : Nat → Prop} {g : Nat → Nat} {a b r i j c : Nat}

theorem secondAll (D : PlusTwo S g a r b (13*b-2)) (ra : r≤a) :
    Pure g (13*(b+r)) := by
  have pr := D.hr;have ab := D.hb
  by_cases q : Band g a b
  · exact second D q
  obtain ⟨c,_,cr,eq⟩ := D.tail rfl q
  obtain ⟨p,hp⟩ := D.cycle
  let T := 2*(a+r)
  let n := T*(p*(b+2))
  have pt : 0<T := by unfold T;omega
  have big : 2*b+2*a+2*r<n := by
    have h := Nat.le_mul_of_pos_left (b+2) hp.1
    have e := Nat.mul_le_mul_left T h
    rw [Nat.mul_add] at e
    have := Nat.mul_le_mul_right b (show 2≤T by unfold T;omega)
    unfold n T at *;omega
  have cp (i d) : g (13*(n+i)+d)=g (13*i+d) := by
    unfold n
    rw [Nat.mul_left_comm T p,Nat.mul_add,←Nat.mul_assoc,Nat.mul_comm 13 p,Nat.mul_assoc,
      Nat.add_assoc,Nat.add_comm]
    exact times (show From g p 0 from fun i _ => hp.2 i) _ _ (by omega)
  have mn : n%T=0 := Nat.mul_mod_right _ _
  have rem (d) (pd : 0<d) (dt : d<T) : (n-d)%T=T-d := by
    have k := Schedule.move pt (show d≤n by unfold T at *;omega)
    rw [mn,Nat.mod_eq_of_lt dt] at k
    omega
  have r1 := rem r pr (by unfold T;omega)
  have r2 := rem (2*r) (by omega) (by unfold T;omega)
  have r3 := rem (2*r+a) (by omega) (by unfold T;omega)
  have r4 := Stripe.move pt (by unfold T;omega) (show (b+c)%T=0 from eq) (n-r)
  have r5 := Stripe.move pt (by unfold T;omega) (show (b+c)%T=0 from eq) (n-2*r)
  have y : Y g (n-r-r)=3 := by
    apply (D.stripe ra cr eq _).2.1.mpr
    unfold Stripe.y
    rw [show n-r-r=n-2*r by omega]
    unfold T at *;omega
  have w : W g (n-r-b)=3 := by
    apply (D.stripe ra cr eq _).2.2.2.mpr
    unfold Stripe.w
    unfold T at *;omega
  have z : Z g (n-r-r-a)=3 := by
    apply (D.stripe ra cr eq _).2.2.1.mpr
    unfold Stripe.z
    rw [show n-r-r-a=n-(2*r+a) by omega]
    unfold T at *;omega
  have y' : Y g (n-r-r-b)=3 := by
    apply (D.stripe ra cr eq _).2.1.mpr
    unfold Stripe.y
    rw [show n-r-r-b=n-2*r-b by omega]
    unfold T at *;omega
  have x : X g (n-r-r)=4 := by
    have := D.line (n-r-r)
    have := D.getX (i:=n-r-r) (k:=4) (by decide)
    omega
  have v := D.right D.su (i:=n-r-r) (j:=n-r) (by omega)
  have u := D.getZ (i:=n-r) (k:=4) (by decide)
  have t := D.line (n-r)
  have p4 : Z g (n-r)=4 := by omega
  have ne := (D.right D.su (i:=n-r) (j:=n+0) (by omega)).2.2
  unfold W at ne;rw [cp] at ne
  have init := (D.earlyWord pr).2.2.2
  rw [start D.ha.1] at init
  exact False.elim (ne (p4.trans init.symm))
end ZSix
