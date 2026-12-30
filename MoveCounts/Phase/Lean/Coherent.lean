import PhasePair
namespace ZSix
open PureGame PureGame.Rigidity Delay Seven Oct
set_option maxHeartbeats 2200000
variable {S : Nat → Prop} {g : Nat → Nat} {a b r v i j d : Nat}

namespace PlusTwo
variable (D : PlusTwo S g a r b v)
include D

theorem loopA (l : 2*(a+r)≤b) (hi : i<2*(a+r)) (hj : j<2*(a+r))
    (e : j+a=i ∨ j+a=i+2*(a+r)) : Z g j+X g i=7 := by
  have pr := D.hr;have pa := D.ha.1
  rcases e with e|e
  · have u := D.reverseXZ (i:=i) (by omega) (by omega)
    rw [show i-a=j by omega] at u;omega
  have h := D.block (i:=j-(a+r)) (by omega) (by omega)
  have k := D.anti (i:=j-(a+r)) (by omega)
  rw [show j-(a+r)+a+r=j by omega] at k
  have f := D.initialX (i:=i) (by omega) (by omega)
  rw [start (by omega : i<a)] at f
  rw [ite_eq_right (by omega : ¬j-(a+r)<r)] at h
  omega

theorem loopR (l : 2*(a+r)≤b) (hi : i<2*(a+r)) (hj : j<2*(a+r))
    (e : j+r=i ∨ j+r=i+2*(a+r)) : X g j=Z g i := by
  rcases e with e|e
  · have h := D.shifted (i:=j) (by omega)
    rw [e] at h;exact h.symm
  have h := D.initialX (i:=i+a) (by omega) (by omega)
  rw [swap D.ha.1] at h
  have f := (D.earlyWord (i:=i) (by omega)).2.2.1
  have k := D.anti (i:=i+a) (by omega)
  rw [show i+a+a+r=j by omega] at k
  have := bits a i;omega

theorem parityY (hi : i<b) :
    Y g i=3 ↔ X g i=4 ∧ Z g i=4 := by
  have := D.line i;have := D.xcap hi;have := D.zcap hi
  constructor
  · omega
  rintro ⟨x,z⟩
  exact D.together hi x (by omega)
end PlusTwo
end ZSix
