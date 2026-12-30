import Front
namespace ZSix
open PureGame PureGame.Rigidity Delay Seven Oct
set_option maxHeartbeats 2200000
variable {S : Nat → Prop} {g : Nat → Nat} {a b r v i j d : Nat}

namespace PlusTwo
variable (D : PlusTwo S g a r b v)
include D

theorem reverseXZ (l : a≤i) (hi : i<b) : X g i+Z g (i-a)=7 := by
  have := D.zcap (i:=i-a) (by omega)
  have := D.xcap hi
  have := D.nine D.ha (Nat.sub_add_cancel l)
  omega

theorem initialX (hi : i<b) (l : i<a+r) : X g i=phase a i := by
  have pa := D.ha.1
  by_cases u : i<a
  · rw [start u];exact (before D.toBoard D.ha u).1
  have k := D.reverseXZ (by omega) hi
  have f := D.earlyWord (i:=i-a) (by omega)
  have t := swap pa (i-a)
  rw [Nat.sub_add_cancel (by omega : a≤i)] at t
  omega

theorem shifted (hi : i+r<b) : Z g (i+r)=X g i := by
  have pa := D.ha.1;have pr := D.hr
  induction i using Nat.strongRecOn with
  | ind i ih =>
    have anti (k) (l : a+r≤k) (u : k≤i+r) : X g k+X g (k-(a+r))=7 := by
      have eq := D.reverseXZ (i:=k) (by omega) (by omega)
      have m := ih (k-(a+r)) (by omega) (by omega)
      rw [show k-(a+r)+r=k-a by omega] at m
      rwa [m] at eq
    have stable (j) (le : j≤i) (rj : r≤j) (diff : X g (j-r)≠X g j) :
        X g (j+r)=X g j := by
      induction j using Nat.strongRecOn with
      | ind j step =>
        by_cases small : j<a+r
        · have e := D.initialX (i:=j) (by omega) small
          by_cases l : j<a
          · have t := D.initialX (i:=j-r) (by omega) (by omega)
            rw [start l] at e;rw [start (by omega : j-r<a)] at t
            omega
          have s := swap pa (j-a)
          rw [Nat.sub_add_cancel (by omega : a≤j)] at s
          have f := D.initialX (i:=j-a) (by omega) (by omega)
          have u := anti (j+r) (by omega) (by omega)
          rw [show j+r-(a+r)=j-a by omega] at u
          omega
        have u := anti j (by omega) (by omega)
        by_cases low : j-r<a+r
        · have k := D.initialX (i:=j-r) (by omega) (by omega)
          have m := D.initialX (i:=j-(a+r)) (by omega) (by omega)
          have s := swap pa (j-(a+r))
          rw [show j-(a+r)+a=j-r by omega] at s
          omega
        have k := anti (j-r) (by omega) (by omega)
        have w := anti (j+r) (by omega) (by omega)
        rw [show j-r-(a+r)=j-(a+r)-r by omega] at k
        rw [show j+r-(a+r)=j-(a+r)+r by omega] at w
        have := step (j-(a+r)) (by omega) (by omega) (by omega) (by omega)
        omega
    have cap := D.xcap (i:=i) (by omega)
    have z := D.zcap hi
    have u := D.line i
    have v' := D.right D.su (i:=i) rfl
    have t := D.line (i+r)
    have ez := D.getZ (i:=i+r) (Nat.le_refl 3)
    rw [Nat.add_sub_cancel] at ez
    by_cases x : X g i=3
    · omega
    have x4 : X g i=4 := by omega
    obtain ⟨_,f⟩ := D.forced (by omega) x4
    have := D.line (i-a)
    by_cases m : Z g (i+r)=4
    · omega
    have yi := D.getY (i:=i) (Nat.le_refl 3) (by omega)
    have ri : r≤i ∧ X g (i-r)=3 := by omega
    have sh := stable i (by omega) ri.1 (by omega)
    have p := D.forced hi (show X g (i+r)=4 by omega)
    have := D.line (i+r-a)
    have e := D.getY (i:=i+r) (Nat.le_refl 3) (by omega)
    rw [Nat.add_sub_cancel] at e
    omega

theorem anti (hi : i+a+r<b) : X g (i+a+r)+X g i=7 ∧ Z g (i+a+r)+Z g i=7 := by
  have m := D.reverseXZ (i:=i+a+r) (by omega) hi
  rw [show i+a+r-a=i+r by omega,D.shifted (by omega)] at m
  have z := D.shifted (i:=i+a) hi
  have k := D.reverseXZ (i:=i+a) (by omega) (by omega)
  rw [Nat.add_sub_cancel] at k
  omega

theorem matchLow (hi : i<b) (xx : X g i=3) (zz : Z g i=3) : Y g i=4 := by
  have := D.line i
  by_cases h : Y g i≤4
  · omega
  rcases D.getY (i:=i) (k:=4) (by decide) (by omega) with e|⟨l,w⟩|⟨l,x⟩|e|e
  · omega
  · have := D.reverseXZ l hi;have := D.line (i-a);omega
  · have h := D.shifted (i:=i-r) (by omega)
    rw [Nat.sub_add_cancel l] at h
    omega
  · omega
  omega
end PlusTwo
end ZSix
