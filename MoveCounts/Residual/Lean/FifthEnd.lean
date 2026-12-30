import FifthFront
namespace ZSix
open PureGame PureGame.Rigidity Delay Seven Oct
set_option maxHeartbeats 2500000
variable {S : Nat → Prop} {g : Nat → Nat} {a b r i j d : Nat}
namespace Mixed11
variable (D : Mixed11 S g a r b)
include D

theorem congruent (ra : r<a) (mod : b%(a+r+1)=a+r-1) : Pure g (13*(b+1)) := by
  have pr := D.hr
  have lt : a≤b := by have := Nat.mod_le b (a+r+1);omega
  have m (d) (ld : d≤a) : (b-d)%(a+r+1)=a+r-1-d := by
    have t := Schedule.step (show d<a+r+1 by omega) b
    have := Nat.mod_lt (b-d) (show 0<a+r+1 by omega)
    omega
  have y : Y g (b-r)=4 := by
    apply (D.bitsBefore ra (i:=b-r) (by omega)).2.2.2.2.1.mpr
    rw [m r (by omega)]
    omega
  have w : W g (b-1)=3 := by
    apply (D.bitsBefore ra (i:=b-1) (by omega)).2.2.2.1.mpr
    rw [m 1 (by omega)]
    omega
  have z := D.bitsBefore ra (i:=b-a) (by omega)
  dsimp only at z
  rw [m a (by omega)] at z
  have t := D.nine D.ha (i:=b-a) (j:=b) (by omega)
  have u := D.four D.su (i:=b-r) (j:=b) (by omega)
  have v := D.left D.short (by decide) (i:=b-1) (j:=b) (by omega)
  have last : X g b≠3 ∧ Y g b≠4 ∧ Z g b≠3 ∧ W g b≠4 := by omega
  apply D.close (by omega)
  · intro s ss
    have h := (D.ps s).mp ss
    simp [eleven] at h;omega
  intro i j c d s hi hj lc ld ss eq
  unfold Live at lc ld
  rcases (D.ps s).mp ss with h|h|h|h
  · simp [eleven] at h
    exact Ne.symm (along D.mex D.sv (by omega))
  · have ij : j<a ∧ b<i+a := by omega
    have sz : Z g i≠3 ∧ W g i≠4 := by
      by_cases n : i=b
      · rw [n];exact last.2.2
      have p := D.bitsBefore ra (i:=i) (by omega)
      dsimp only at p
      have q := m (b-i) (by omega)
      rw [Nat.sub_sub_self (by omega : i≤b)] at q
      omega
    have f := before D.toBoard D.ha ij.1
    have j' : c=10 ∧ d=6 ∨ c=12 ∧ d=8 := by omega
    rcases j' with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rw [f.1];exact sz.1
    rw [f.2.1];exact sz.2
  · have ij : j<r ∧ b<i+r := by omega
    have xy : X g i≠3 ∧ Y g i≠4 := by
      by_cases n : i=b
      · rw [n];exact ⟨last.1,last.2.1⟩
      have p := D.bitsBefore ra (i:=i) (by omega)
      dsimp only at p
      have q := m (b-i) (by omega)
      rw [Nat.sub_sub_self (by omega : i≤b)] at q
      omega
    have f := D.head ij.1
    have j' : c=6 ∧ d=10 ∨ c=8 ∧ d=12 := by omega
    rcases j' with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact fun l => xy.1 (l.trans f.2.1)
    exact fun l => xy.2 (l.trans f.2.2)
  exact Ne.symm (along D.mex D.short (by omega))

theorem gapMod (ra : r<a) (pr : 2≤r) :
    b%(a+r+1)≤1 ∨ 2*r≤b%(a+r+1) := by
  let m := b%(a+r+1)
  have p := D.hr
  have le : m≤b := Nat.mod_le _ _
  have ml : m<a+r+1 := Nat.mod_lt _ (by omega)
  by_cases e : m≤1 ∨ 2*r≤m
  · exact e
  let d := min r m-1
  have dl : 1≤d ∧ d<r ∧ d<m ∧ 1≤m-d ∧ m-d≤r := by unfold d;omega
  have loc (j) (u : j≤m) : (b-j)%(a+r+1)=m-j := by
    have t := Schedule.step (show j<a+r+1 by omega) b
    have := Nat.mod_lt (b-j) (show 0<a+r+1 by omega)
    unfold m at *;omega
  have y := D.bitsBefore ra (i:=b-d) (by omega)
  have z := D.bitsBefore ra (i:=b-d-1) (by omega)
  dsimp only at y z
  rw [loc d (by omega)] at y
  rw [Nat.sub_sub,loc (d+1) (by omega)] at z
  exact False.elim (D.boundary (d:=d) (by omega) (by omega) (by omega) ⟨y.2.2.2.2.1.mpr
    (by omega),by rw [Nat.sub_sub];exact z.2.2.1.mpr (by omega)⟩)
end Mixed11
end ZSix
