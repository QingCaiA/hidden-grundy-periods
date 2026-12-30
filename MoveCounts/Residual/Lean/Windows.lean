import Ribbon
import Second
namespace ZSix
open PureGame PureGame.Rigidity Delay Seven Oct
set_option maxHeartbeats 2200000
variable {S : Nat → Prop} {g : Nat → Nat} {a b r v i j d : Nat}

namespace PlusTwo
variable (D : PlusTwo S g a r b v)
include D

theorem beforeL (ra : r≤a) (hi : i<b) (lt : i<a+r) : Z g i=3 := by
  have pr := D.hr
  have ne : Y g i≠3 := by
    by_cases e : i<a
    · have : Y g i=4 := (before D.toBoard D.ha e).2.1
      omega
    have x : X g (i-r)=3 := (before D.toBoard D.ha (by omega)).1
    have h := (D.right D.su (i:=i-r) (j:=i) (by omega)).1
    omega
  by_cases z : Z g i=3
  · exact z
  have := D.zcap hi
  have h := D.getZ (i:=i) (Nat.le_refl 3) (by omega)
  have t : Y g (i-r)=4 := (before D.toBoard D.ha (by omega)).2.1
  omega

theorem plateau (ra : r≤a) (hi : i<b) (lo : a≤i) (lt : i<2*a+r) : X g i=4 := by
  have := D.nine D.ha (Nat.sub_add_cancel lo)
  have := D.xcap hi
  have := D.beforeL ra (i:=i-a) (by omega) (by omega)
  omega

theorem emptyStrip (tag : v=13*b-4) (ra : r≤a) :
    b≤a+r ∨ 3*a+r≤b := by
  have ab := D.hb
  by_cases h : b≤a+r ∨ 3*a+r≤b
  · exact h
  let j := max (a+r) (b-a)
  have bounds : j<b ∧ a+r≤j ∧ j<2*a+r ∧ b≤j+a := by unfold j;omega
  have x := D.plateau ra bounds.1 (by omega) (by omega)
  have l := D.plateau ra (i:=j-r) (by omega) (by omega) (by omega)
  have t := D.firstWindow tag bounds.1 (by omega)
  have y := D.line j
  have k := D.getY (i:=j) (Nat.le_refl 3) (by omega)
  have := (D.forced bounds.1 x).2
  have := D.line (j-a)
  omega

end PlusTwo

theorem oddWidth {d t : Nat} (hd : 0<d) (dt : d≤t)
    (P : Nat → Prop) (flip : ∀ i, 1≤i → i+d≤t → (P i ↔ ¬P (i+d)))
    (front : ∀ i, 1≤i → i≤d → P i) (last : ∀ i, i≤t → t<i+d → P i) :
    ∃ k, t=d*(2*k+1) := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases h : t=d
    · exact ⟨0,by simp [h]⟩
    have no (i) (lo : d<i) (hi : i≤2*d) (le : i≤t) : ¬P i := by
      have n := (flip (i-d) (by omega) (by omega)).mp (front _ (by omega) (by omega))
      rwa [Nat.sub_add_cancel (by omega : d≤i)] at n
    have len : 3*d≤t := by
      by_cases l : 3*d≤t
      · exact l
      let i := min t (2*d)
      exact False.elim (no i (by unfold i;omega) (by unfold i;omega) (by unfold i;omega)
        (last i (by unfold i;omega) (by unfold i;omega)))
    have back (i) (hi : i≤t-2*d) (lt : t-2*d<i+d) : P i := by
      apply (flip i (by omega) (by omega)).mpr
      intro u
      exact (flip (i+d) (by omega) (by omega)).mp u (last _ (by omega) (by omega))
    obtain ⟨k,e⟩ := ih (t-2*d) (by omega) (by omega)
      (fun i l u => flip i l (by omega)) back
    refine ⟨k+1,?_⟩
    rw [show 2*(k+1)+1=2*k+1+2 by omega,Nat.mul_add d _ 2,Nat.mul_comm d 2]
    omega

theorem firstCut (D : PlusTwo S g a r b (13*b-4)) (ra : r≤a) :
    (∃ k, r=(b-a)*(2*k+1)) ∨ 3*a+r≤b := by
  have ab := D.hb
  rcases D.emptyStrip rfl ra with e|e
  · obtain ⟨P,h,f,l⟩ := D.width ra (by omega)
    exact .inl (oddWidth (by omega) (by omega) P h f l)
  exact .inr e

theorem secondCut (D : PlusTwo S g a r b (13*b-2)) (ra : r≤a)
    (short : b≤2*a+r) : Pure g (13*(b+r)) := by
  have ab := D.hb
  have low : 2*a≤b := by
    by_cases l : 2*a≤b
    · exact l
    have thin' := thin D.ps D.ha.1 (by omega)
    exact False.elim (forbidLeft D.toBoard D.ha thin' (b:=b) (j:=b-a) (d:=a)
      D.sv (by omega) (by omega) (by omega) (by omega)
      (before D.toBoard D.ha (i:=b-a) (by omega)).2.1
      (D.beforeL ra (i:=b-a) (by have := D.ha.1;omega) (by omega)))
  exact second D (fun _ h _ => D.plateau ra h (by omega) (by omega))
end ZSix
