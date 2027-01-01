import StepTwo
noncomputable section
namespace Residual
open PureGame Delay Seven ZSix
set_option maxHeartbeats 3000000
variable {S : Nat → Prop} {g : Nat → Nat} {a r b d i : Nat}

def Gain (g : Nat → Nat) (q i : Nat) : Prop := ¬z g i ∧ z g (i+q)
def Loss (g : Nat → Nat) (q i : Nat) : Prop := z g i ∧ ¬z g (i+q)

namespace Narrow
variable (D : Narrow S g a r b d)
include D

theorem gainBack (lo : a+r≤i) (h : Gain g (b+r) i) : Loss g (b+r) (i-a-r) := by
  have v := pairZ D.toPlusTwo (i:=i+(b+r)) (by omega)
  rw [show i+(b+r)-b=i+r by omega,Nat.add_sub_cancel] at v
  have on := ((v.mp h.2).2.2).resolve_right h.1
  have f := (Step.invariant D (i+r)).up (by omega)
  rw [Nat.add_sub_cancel,show i+r-a-r-r=i-a-r by omega] at f
  have e := (Step.invariant D (i+(b+r))).dis (by omega)
  rw [show i+(b+r)-a-r=i-a-r+(b+r) by omega] at e
  exact ⟨f h.1 on, fun t => e ⟨h.2,t⟩⟩

theorem lossBack (lo : a+r≤i) (h : Loss g (b+r) i) : Gain g (b+r) (i-a-r) := by
  have v := pairZ D.toPlusTwo (i:=i+(b+r)) (by omega)
  rw [show i+(b+r)-b=i+r by omega,Nat.add_sub_cancel,show i+(b+r)-r=i+b by omega] at v
  have a0 : ¬y g (i+b) := by
    have u := D.yZero (i+b)
    rw [Nat.add_sub_cancel] at u
    exact fun e => u.mp e (.inr (.inr (.inr ⟨by omega,h.1⟩)))
  have m : y g (i+(b+r)) :=
    Classical.byContradiction (fun q => h.2 (v.mpr ⟨q,a0,.inr h.1⟩))
  have t := ((pairY D.toPlusTwo (i:=i+(b+r)) (by omega)).mp m).2.1
  rw [show i+(b+r)-r-b=i by omega,show i+(b+r)-a-r=i-a-r+(b+r) by omega] at t
  exact ⟨fun e => (Step.invariant D i).dis lo ⟨h.1,e⟩,
    t.resolve_right (fun u => D.sep i ⟨u.2,h.1⟩)⟩

theorem rewind (i k : Nat) (f : Gain g (b+r) (i+2*(a+r)*k)) : Gain g (b+r) i := by
  induction k with
  | zero => simpa using f
  | succ k ih =>
    rw [Nat.mul_succ] at f
    apply ih
    have t := D.gainBack (by omega) f
    have u := D.lossBack (by omega) t
    rwa [show i+(2*(a+r)*k+2*(a+r))-a-r-a-r=i+2*(a+r)*k by omega] at u

theorem lastOn : z g (b+r-1) := by
  have pa := D.ha.1;have big := D.size;have da := D.da;have ar := D.large;have pd := D.pd
  have f := D.root
  have w := D.earlyWord (i:=r-1) (by omega)
  rw [D.finalPhase _ (by omega) (by omega)] at w
  have k := D.right D.su (i:=b-1) (j:=b+r-1) (by omega)
  have e := D.line (b-1)
  have l := D.zZero (b+r-1)
  rw [show b+r-1-r=b-1 by omega,show b+r-1-b=r-1 by omega] at l
  unfold z
  omega

theorem stop : ¬z g (b+d+(a+r)-1) := by
  have pa := D.ha.1;have big := D.size;have da := D.da;have ar := D.large;have pd := D.pd
  have u := D.earlyWord (i:=a+d-1) (by omega)
  have w := D.earlyWord (i:=d-1) (by omega)
  rw [show a+d-1=d-1+a by omega,swap pa,start (by omega : d-1<a)] at u
  rw [show d-1+a=a+d-1 by omega] at u
  rw [start (by omega : d-1<a)] at w
  have h := D.anti (i:=d-1) (by omega)
  rw [show d-1+a+r=a+d-1+r by omega] at h
  have k := D.wZero (a+d-1+r)
  rw [Nat.add_sub_cancel] at k
  have m := D.zZero (b+d+(a+r)-1)
  rw [show b+d+(a+r)-1-b=a+d-1+r by omega] at m
  unfold z
  omega

theorem impossible : False := by
  have pa := D.ha.1;have big := D.size;have da := D.da;have ar := D.large
  obtain ⟨p,hp⟩ := D.cycle
  let T := 2*(a+r)
  let n := (b+d+T)*p
  have np : 0<n := Nat.mul_pos (by unfold T;omega) hp.1
  have copy (i c : Nat) : g (13*(n+i)+c)=g (13*i+c) := by
    have k := times (show From g p 0 from fun x _ => hp.2 x) (13*(b+d+T)) (13*i+c) (by omega)
    unfold n
    rw [Nat.mul_add,←Nat.mul_assoc,Nat.mul_comm (13*(b+d+T)) p]
    rw [Nat.add_comm (p*_) _,Nat.add_right_comm]
    exact k
  have f : Gain g (b+r) (n-1) := by
    have k := D.nine D.ha (i:=n-1) (j:=n+(a-1)) (by omega)
    have u := before D.toBoard D.ha (i:=a-1) (by omega)
    have t := D.lastOn
    unfold Gain z Z
    unfold X at k
    rw [copy] at k
    rw [show n-1+(b+r)=n+(b+r-1) by omega,copy]
    exact ⟨fun e => k.1 (e.trans u.1.symm),t⟩
  have div : T ∣ b+d+T := Nat.dvd_add (Nat.dvd_of_mod_eq_zero D.key) (Nat.dvd_refl T)
  obtain ⟨w,hw⟩ := div
  let k := w*(p-1)
  have h : (b+d+T)*(p-1)=T*k := by
    rw [hw,Nat.mul_assoc]
  have eq : n-1=(b+d+T-1)+2*(a+r)*k := by
    change (b+d+T)*(p-1)=2*(a+r)*k at h
    have pp := hp.1
    unfold n
    rw [Nat.mul_sub,Nat.mul_one] at h
    have := Nat.le_mul_of_pos_right (b+d+T) pp
    unfold T at *;omega
  rw [eq] at f
  have m := D.rewind _ _ f
  have x := D.gainBack (by unfold T;omega) m
  apply D.stop
  rw [show b+d+T-1-a-r=b+d+(a+r)-1 by unfold T;omega] at x
  exact x.1
end Narrow
end Residual
