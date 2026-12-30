import FirstStripe
namespace ZSix
open PureGame PureGame.Rigidity Delay Seven Oct
set_option maxHeartbeats 2200000
variable {S : Nat → Prop} {g : Nat → Nat} {a b r v i j d : Nat}

namespace PlusTwo
variable (D : PlusTwo S g a r b (13*b-4))
include D

def widthLast (a r b : Nat) := min r (a+r-b%(2*(a+r)))

theorem stage (ra : r≤a) (t : Nat) (ht : t<a+2*r) :
    (X g (b+t)=3 ↔ a+r≤t) ∧
    (Y g (b+t)=3 ↔ widthLast a r b≤t ∧ t<a+r) ∧
    (Z g (b+t)=3 ↔ t<widthLast a r b) ∧
    (W g (b+t)=3 ↔ widthLast a r b+r≤t) := by
  have pa := D.ha.1;have pr := D.hr;have ab := D.hb
  have pl := D.place ra
  let f := b%(2*(a+r))
  let h := widthLast a r b
  have fh : h=min r (a+r-f) := rfl
  change a≤f+r ∧ f≤a+r at pl
  have tick (l : b<2*(a+r)) : f=b := Nat.mod_eq_of_lt l
  have front (t d) (td : t<d) (da : d≤a) :
      (b+t-d)%(2*(a+r))+d=f+t ∨
        (b+t-d)%(2*(a+r))+d=f+t+2*(a+r) := by
    have v := Schedule.step (show d-t<2*(a+r) by omega) b
    rw [show b-(d-t)=b+t-d by omega] at v
    unfold f;omega
  induction t using Nat.strongRecOn with
  | ind t ih =>
    have base : (Z g (b+t-b)=3 ↔ t<a+r) ∧ W g (b+t-b)≠3 := by
      rw [Nat.add_sub_cancel_left]
      by_cases l : t<b
      · have p := D.baseProfile ra l
        unfold Stripe.z Stripe.w at p
        rw [Nat.mod_eq_of_lt (show t<2*(a+r) by omega)] at p
        omega
      have p := ih (t-b) (by omega) (by omega)
      rw [Nat.add_sub_of_le (by omega : b≤t)] at p
      have := tick (by omega)
      change _ ∧ _ ∧ (_ ↔ t-b<h) ∧ (_ ↔ h+r≤t-b) at p
      omega
    have prevA : (Z g (b+t-a)=3 ↔ a≤f+t ∧ t<a+h) ∧
        (W g (b+t-a)=3 ↔ f+t<a ∨ a+h+r≤t) := by
      by_cases m : t<a
      · have p := D.baseProfile (i:=b+t-a) ra (by omega)
        have u := front t a m (by omega)
        have l := Nat.mod_lt (b+t-a) (show 0<2*(a+r) by omega)
        unfold Stripe.z Stripe.w at p
        omega
      have p := ih (t-a) (by omega) (by omega)
      rw [show b+(t-a)=b+t-a by omega] at p
      change _ ∧ _ ∧ (_ ↔ t-a<h) ∧ (_ ↔ h+r≤t-a) at p
      omega
    have prevR : (X g (b+t-r)=3 ↔ t<h) ∧ (Y g (b+t-r)=3 ↔ h+r≤t) ∧
        (h≤t → (Z g (b+t-r)=3 ↔ t<h+r)) := by
      by_cases m : t<r
      · have p := D.baseProfile (i:=b+t-r) ra (by omega)
        have u := front t r m (by omega)
        have l := Nat.mod_lt (b+t-r) (show 0<2*(a+r) by omega)
        unfold Stripe.x Stripe.y Stripe.z at p
        omega
      have p := ih (t-r) (by omega) (by omega)
      rw [show b+(t-r)=b+t-r by omega] at p
      change _ ∧ (_ ↔ h≤t-r ∧ t-r<a+r) ∧ (_ ↔ t-r<h) ∧ _ at p
      omega
    have x : X g (b+t)=3 ↔ a+r≤t := by rw [D.baseX];omega
    have y : Y g (b+t)=3 ↔ h≤t ∧ t<a+r := by rw [D.baseY];omega
    have z : Z g (b+t)=3 ↔ t<h := by rw [D.baseZ];omega
    have w : W g (b+t)=3 ↔ h+r≤t := by rw [D.baseW];omega
    exact ⟨x,y,z,w⟩
end PlusTwo
end ZSix
