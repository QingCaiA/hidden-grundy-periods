import FourthPhase
import FourthGap
namespace ZSix
open PureGame PureGame.Rigidity Delay Seven Oct
set_option maxHeartbeats 2100000
variable {S : Nat → Prop} {g : Nat → Nat} {a b r i j : Nat}

namespace Plus
variable (D : Fourth S g a r b)
include D

theorem pairW (hi : i<b) : W g (i+r)=X g i := by
  have t := D.four D.su (i:=i) rfl
  have l := D.line (i+r)
  rcases D.pair hi with ⟨h,k⟩|⟨h,k⟩
  · by_cases w : W g (i+r)=3
    · omega
    have e := D.lastW (i:=i+r) (Nat.le_refl 3) (by omega)
    rw [Nat.add_sub_cancel] at e
    omega
  by_cases w : W g (i+r)≤4
  · omega
  have e := D.lastW (i:=i+r) (k:=4) (by decide) (by omega)
  rw [Nat.add_sub_cancel] at e
  omega

theorem crossV (hi : i<b) :
    Y g (i+a+r)≠X g i ∧ Z g (i+a+r)≠Y g i ∧ W g (i+a+r)≠Z g i := by
  have pa := D.ha.1;have hr := D.hr;have ab := D.hb
  have y := (D.nine D.ha (i:=i+r) (j:=i+a+r) (by omega)).2
  rw [D.pairW hi] at y
  have t := D.four D.su (i:=i+a) rfl
  have h := D.pair hi
  have w := D.extend hi
  have k := D.line i
  by_cases z : Z g i=3
  · have := D.startZ hi z;omega
  by_cases x : X g i=4
  · have z4 : Z g i=4 := by
      by_cases l : Z g i≤4
      · omega
      rcases D.firstZ hi (k:=4) (by decide) (by omega) with e|⟨le,u⟩
      · omega
      have := D.adjacent hi le (by omega);omega
    omega
  have xx : X g i=3 := by omega
  have ww := D.pairW hi
  have last := D.line (i+a+r)
  have xy := D.four D.su (i:=i) rfl
  have back : b≤i+a+r → Y g (i+a+r-b)=4 ∧ Z g (i+a+r-b)≠4 := by
    intro l
    have ph := D.separate hi xx z (j:=i+a+r-b) (by omega)
    have := D.xbit (i:=i+a+r-b) (by omega) ph
    have := D.line (i+a+r-b);omega
  have x0 : X g (i+a+r)=3 := by
    by_cases f : X g (i+a+r)=3
    · exact f
    have src := D.xsrc (i:=i+a+r) (by omega)
    rw [show i+a+r-a=i+r by omega] at src
    rcases src with e|⟨l,e⟩
    · omega
    have := back l;omega
  have y1 : Y g (i+a+r)=4 := by
    by_cases f : Y g (i+a+r)≤4
    · omega
    have src := D.ysrc (i:=i+a+r) (by omega)
    rw [show i+a+r-a=i+r by omega] at src
    rcases src with e|e|⟨l,e⟩
    · omega
    · omega
    have := back l;omega
  have endW : W g (i+a+r)=3 := by
    by_cases d : W g (i+a+r)=3
    · exact d
    have l := D.lastW (i:=i+a+r) (Nat.le_refl 3) (by omega)
    rw [Nat.add_sub_cancel] at l
    omega
  omega

theorem crossU (hi : i<r) :
    X g (i+a+b)≠Z g i ∧ Y g (i+a+b)≠W g i := by
  have pa := D.ha.1;have hr := D.hr;have ab := D.hb
  have l := D.left D.sv (by omega) (i:=i+a) rfl
  have e := swap pa i
  have u := D.shortWord hi
  rcases bits a i with ph|ph
  · have z := D.zone (i:=i+a) (by omega) (by omega)
    have f := D.line (i+a)
    have y : Y g (i+a)=3 := by
      by_cases h : i<b
      · have := D.extend h;omega
      have k := D.shortWord (i:=i+a-b) (by omega)
      have s := D.shiftB (by omega) (i+a-b)
      rw [Nat.sub_add_cancel (by omega : b≤i+a)] at s
      have ne := D.nine D.ha (i:=i) rfl
      by_cases h' : Y g (i+a)=3
      · exact h'
      obtain ⟨j,c,t,ss,lv,eq,val⟩ := D.reach (i:=i+a) (r:=8) (by decide) (Nat.le_refl 3)
        (show 3<Y g (i+a) by omega)
      have p := (D.ps t).mp ss
      simp [ten] at p
      unfold Live at lv
      have pos : (13*j+c=13*(i+a)+6) ∨ (13*j+c=13*i+12) ∨
          (13*j+c=13*(i+a-b)+10) := by omega
      rcases pos with t|t|t <;> rw [t] at val
      · change X g (i+a)=3 at val;omega
      · change W g i=3 at val;omega
      change Z g (i+a-b)=3 at val;omega
    omega
  have k := D.xbit (i:=i+a) (by omega) (by omega)
  have ne := D.left D.sv (by omega) (i:=i) rfl
  have f := D.line (i+a+b)
  by_cases h : X g (i+a+b)=3
  · omega
  have src := D.xsrc (i:=i+a+b) (by omega)
  rw [Nat.add_sub_cancel,show i+a+b-a=i+b by omega] at src
  omega

theorem crossS (hi : i<a) : Z g (b+r+i)≠X g i ∧ W g (b+r+i)≠Y g i := by
  have ab := D.hb
  have k := D.gap (i:=b+i-a) (by omega) (by omega)
  have h := D.extend (i:=b+i-a) (by omega)
  rw [Nat.sub_add_cancel (by omega : a≤b+i)] at h
  have f := D.four D.su (i:=b+i) (j:=b+r+i) (by omega)
  have x : X g i=3 := (before D.toBoard D.ha hi).1
  have y : Y g i=4 := (before D.toBoard D.ha hi).2.1
  omega
end Plus

theorem fourth (D : Fourth S g a r b) : Pure g (13*(a+r+b)) := by
  have pa := D.ha.1;have hr := D.hr;have ab := D.hb
  apply D.close (by omega)
  · intro s ss
    have h := (D.ps s).mp ss
    simp [ten] at h;omega
  intro i j c d s hi hj lc ld ss eq
  unfold Live at lc ld
  rcases (D.ps s).mp ss with m|m|m|m
  · simp [ten] at m;omega
  · have h := D.crossS (i:=j) (by omega)
    rw [show i=b+r+j by omega]
    have e : c=10 ∧ d=6 ∨ c=12 ∧ d=8 := by omega
    rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact h.1
    exact h.2
  · have h := D.crossU (i:=j) (by omega)
    rw [show i=j+a+b by omega]
    have e : c=6 ∧ d=10 ∨ c=8 ∧ d=12 := by omega
    rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact h.1
    exact h.2
  have h := D.crossV (i:=j) (by omega)
  rw [show i=j+a+r by omega]
  have e : c=8 ∧ d=6 ∨ c=10 ∧ d=8 ∨ c=12 ∧ d=10 := by omega
  rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact h.1
  · exact h.2.1
  exact h.2.2
end ZSix
