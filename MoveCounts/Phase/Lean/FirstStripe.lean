import SecondEnd
import Ribbon
namespace ZSix
open PureGame PureGame.Rigidity Delay Seven Oct
set_option maxHeartbeats 2200000
variable {S : Nat → Prop} {g : Nat → Nat} {a b r v i j d : Nat}

namespace PlusTwo
variable (D : PlusTwo S g a r b (13*b-4))
include D
theorem baseX (i) : X g i=3 ↔ ¬((a≤i ∧ Z g (i-a)=3) ∨ (b≤i ∧ Z g (i-b)=3)) := by
  constructor
  · rintro h (⟨l,v⟩|⟨l,v⟩)
    · exact (D.nine D.ha (Nat.sub_add_cancel l)).1 (v.trans h.symm)
    exact (D.back (Nat.sub_add_cancel l)).1 (v.trans h.symm)
  intro h
  by_cases u : X g i=3
  · exact u
  have := D.line i;have := D.hb
  have := D.getX (i:=i) (Nat.le_refl 3) (by omega)
  omega

theorem baseY (i) : Y g i=3 ↔ ¬(X g i=3 ∨ (a≤i ∧ W g (i-a)=3) ∨ (r≤i ∧ X g (i-r)=3) ∨ (b≤i ∧ W g (i-b)=3)) := by
  constructor
  · rintro h (v|⟨l,v⟩|⟨l,v⟩|⟨l,v⟩)
    · exact (D.line i).2.2.2.2.1 (v.trans h.symm)
    · exact (D.nine D.ha (Nat.sub_add_cancel l)).2 (v.trans h.symm)
    · exact (D.right D.su (Nat.sub_add_cancel l)).1 (v.trans h.symm)
    exact (D.back (Nat.sub_add_cancel l)).2 (v.trans h.symm)
  intro h
  by_cases u : Y g i=3
  · exact u
  have := D.line i;have := D.hb
  have := D.getY (i:=i) (Nat.le_refl 3) (by omega)
  omega

theorem baseZ (i) : Z g i=3 ↔ ¬(Y g i=3 ∨ (r≤i ∧ Y g (i-r)=3)) := by
  constructor
  · rintro h (v|⟨l,v⟩)
    · exact (D.line i).2.2.2.2.2.1 (v.trans h.symm)
    exact (D.right D.su (Nat.sub_add_cancel l)).2.1 (v.trans h.symm)
  intro h
  by_cases u : Z g i=3
  · exact u
  have := D.line i;have := D.hb
  have := D.getZ (i:=i) (Nat.le_refl 3) (by omega)
  omega

theorem baseW (i) : W g i=3 ↔ ¬(Z g i=3 ∨ (r≤i ∧ Z g (i-r)=3)) := by
  constructor
  · rintro h (v|⟨l,v⟩)
    · exact (D.line i).2.2.2.2.2.2 (v.trans h.symm)
    exact (D.right D.su (Nat.sub_add_cancel l)).2.2 (v.trans h.symm)
  intro h
  by_cases u : W g i=3
  · exact u
  have := D.line i;have := D.hb
  have := D.getW (i:=i) (Nat.le_refl 3) (by omega)
  omega


theorem baseProfile (ra : r≤a) (hi : i<b) :
    (X g i=3 ↔ Stripe.x a r i) ∧ (Y g i=3 ↔ Stripe.y a r i) ∧
    (Z g i=3 ↔ Stripe.z a r i) ∧ (W g i=3 ↔ Stripe.w a r i) := by
  have pa := D.ha.1;have pr := D.hr
  have shift (k) (e : k<a+r) (l : k<b) :
      (X g k=3 ↔ k<a) ∧ Z g k=3 := by
    have h := D.block l e
    have q : k<a → phase a k=3 := fun w => start w
    have z : a≤k → phase a k=4 := by
      intro v
      have f := swap pa (k-a)
      rw [Nat.sub_add_cancel v,start (by omega : k-a<a)] at f
      omega
    by_cases t : k<a
    · have := q t
      split at h <;> omega
    have := z (by omega)
    split at h <;> omega
  let m := i%(2*(a+r))
  have l : m<b := Nat.lt_of_le_of_lt (Nat.mod_le _ _) hi
  have f : X g i=X g m ∧ Z g i=Z g m := D.reduceMod hi
  have h : m<2*(a+r) := Nat.mod_lt _ (by omega)
  have eq : (X g i=3 ↔ m<a ∨ 2*a+r≤m) ∧ (Z g i=3 ↔ m<a+r) := by
    by_cases k : m<a+r
    · have := shift _ k l;omega
    have u := shift (m-(a+r)) (by omega) (by omega)
    have t := D.anti (i:=m-(a+r)) (by omega)
    rw [show m-(a+r)+a+r=m by omega] at t
    have := D.xcap (i:=m-(a+r)) (by omega)
    omega
  have xz := D.xcap hi;have zz := D.zcap hi;have := D.line i
  have u : Y g i=3 ↔ X g i=4 ∧ Z g i=4 := by
    constructor
    · omega
    rintro ⟨x,z⟩;exact D.together hi x (by omega)
  refine ⟨eq.1,?_,eq.2,?_⟩
  · change Y g i=3 ↔ a+r≤m ∧ m<2*a+r
    omega
  rw [D.baseW]
  change _ ↔ a+2*r≤m
  by_cases ri : i<r
  · have : m=i := Nat.mod_eq_of_lt (by omega)
    omega
  have p := Schedule.step (show r<2*(a+r) by omega) i
  have t := Nat.mod_lt (i-r) (show 0<2*(a+r) by omega)
  have val : Z g (i-r)=3 ↔ (i-r)%(2*(a+r))<a+r := by
    let k := (i-r)%(2*(a+r))
    have l' : k<b := Nat.lt_of_le_of_lt (Nat.mod_le _ _) (by omega)
    have n : Z g (i-r)=Z g k := (D.reduceMod (i:=i-r) (by omega)).2
    by_cases s : k<a+r
    · exact iff_of_true (n.trans (shift k s l').2) s
    have bnd : k<2*(a+r) := t
    have u' := shift (k-(a+r)) (by omega) (by omega)
    have t' := D.anti (i:=k-(a+r)) (by omega)
    rw [show k-(a+r)+a+r=k by omega] at t'
    exact iff_of_false (by omega) s
  unfold m at *;omega

theorem place (ra : r≤a) :
    a≤b%(2*(a+r))+r ∧ b%(2*(a+r))≤a+r := by
  let T := 2*(a+r)
  let f := b%T
  have pr := D.hr;have ab := D.hb
  have h : f<T := Nat.mod_lt _ (by unfold T;omega)
  have le : f≤b := Nat.mod_le _ _
  have gap (i) (l : i<b) (k : b≤i+a) : i%T<a+r ∨ 2*a+r≤i%T := by
    have g := D.firstWindow rfl l k
    have q := D.baseProfile ra l
    unfold Stripe.x Stripe.z at q
    unfold T;omega
  have low : a≤f+r := by
    by_cases t : a≤f+r
    · exact t
    have ge : T≤b := by
      by_cases m : b<T
      · have e : f=b := Nat.mod_eq_of_lt m;omega
      omega
    have u := gap (b-(f+r+1)) (by omega) (by omega)
    have v := Schedule.step (show f+r+1<T by unfold T;omega) b
    have := Nat.mod_lt (b-(f+r+1)) (show 0<T by omega)
    unfold f at *
    unfold T at *;omega
  refine ⟨low,?_⟩
  change f≤a+r
  by_cases s : f≤a+r
  · exact s
  let d := max 1 (f-(2*a+r)+1)
  have e : 1≤d ∧ d≤a ∧ a+r≤f-d ∧ f-d<2*a+r := by unfold d T at *;omega
  have u := gap (b-d) (by omega) (by omega)
  have v := Schedule.step (show d<T by omega) b
  have := Nat.mod_lt (b-d) (show 0<T by omega)
  unfold f at *;omega
end PlusTwo
end ZSix
