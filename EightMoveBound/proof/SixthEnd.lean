import HighRows
import ChartStep
namespace ZSix
open PureGame PureGame.Rigidity Delay Seven Oct Schedule
set_option maxHeartbeats 2200000
variable {S : Nat → Prop} {g : Nat → Nat} {a b r i j : Nat}
namespace TwoFour
variable (D : TwoFour S g a r b)
include D
theorem grid (C : Chart a r b) (ra : r<a) (i) :
    (X g i=3 ↔ C.X3 i) ∧
    (Y g i=3 ↔ C.Y3 i) ∧
    (Z g i=3 ↔ C.Z3 i) ∧
    (W g i=3 ↔ C.W3 i) ∧
    (X g i=4 ↔ C.X4 i) ∧
    (Y g i=4 ↔ C.Y4 i) ∧
    (Z g i=4 ↔ C.Z4 i) ∧
    (W g i=4 ↔ C.W4 i) := by
  have pr := D.hr
  have rb := D.rb
  induction i using Nat.strongRecOn with
  | ind i ih =>
    have sX3a : seen (fun k => Z g k=3) i a ↔ a≤i ∧ C.Z3 (i-a) := by
      unfold seen
      by_cases l : a≤i
      · simp only [(ih (i-a) (by omega)).2.2.1]
      simp [l]
    have sX31 : seen (fun k => Y g k=3) i 1 ↔ 1≤i ∧ C.Y3 (i-1) := by
      unfold seen
      by_cases l : 1≤i
      · simp only [(ih (i-1) (by omega)).2.1]
      simp [l]
    have hX3 : (X g i=3 ↔ C.X3 i) := by
      rw [D.rowX,sX3a,sX31]
      exact (C.stepX3 pr ra i).symm
    have sY3a : seen (fun k => W g k=3) i a ↔ a≤i ∧ C.W3 (i-a) := by
      unfold seen
      by_cases l : a≤i
      · simp only [(ih (i-a) (by omega)).2.2.2.1]
      simp [l]
    have sY31 : seen (fun k => Z g k=3) i 1 ↔ 1≤i ∧ C.Z3 (i-1) := by
      unfold seen
      by_cases l : 1≤i
      · simp only [(ih (i-1) (by omega)).2.2.1]
      simp [l]
    have hY3 : (Y g i=3 ↔ C.Y3 i) := by
      rw [D.rowY,hX3,sY3a,sY31]
      exact (C.stepY3 pr ra i).symm
    have sZ31 : seen (fun k => W g k=3) i 1 ↔ 1≤i ∧ C.W3 (i-1) := by
      unfold seen
      by_cases l : 1≤i
      · simp only [(ih (i-1) (by omega)).2.2.2.1]
      simp [l]
    have sZ3r : seen (fun k => X g k=3) i r ↔ r≤i ∧ C.X3 (i-r) := by
      unfold seen
      by_cases l : r≤i
      · simp only [(ih (i-r) (by omega)).1]
      simp [l]
    have sZ3b : seen (fun k => X g k=3) i b ↔ b≤i ∧ C.X3 (i-b) := by
      unfold seen
      by_cases l : b≤i
      · simp only [(ih (i-b) (by omega)).1]
      simp [l]
    have hZ3 : (Z g i=3 ↔ C.Z3 i) := by
      rw [D.rowZ,hY3,sZ31,sZ3r,sZ3b]
      exact (C.stepZ3 pr ra i).symm
    have sW3r : seen (fun k => Y g k=3) i r ↔ r≤i ∧ C.Y3 (i-r) := by
      unfold seen
      by_cases l : r≤i
      · simp only [(ih (i-r) (by omega)).2.1]
      simp [l]
    have sW3b : seen (fun k => Y g k=3) i b ↔ b≤i ∧ C.Y3 (i-b) := by
      unfold seen
      by_cases l : b≤i
      · simp only [(ih (i-b) (by omega)).2.1]
      simp [l]
    have hW3 : (W g i=3 ↔ C.W3 i) := by
      rw [D.rowW,hZ3,sW3r,sW3b]
      exact (C.stepW3 pr ra i).symm
    have sX4a : seen (fun k => Z g k=4) i a ↔ a≤i ∧ C.Z4 (i-a) := by
      unfold seen
      by_cases l : a≤i
      · simp only [(ih (i-a) (by omega)).2.2.2.2.2.2.1]
      simp [l]
    have sX41 : seen (fun k => Y g k=4) i 1 ↔ 1≤i ∧ C.Y4 (i-1) := by
      unfold seen
      by_cases l : 1≤i
      · simp only [(ih (i-1) (by omega)).2.2.2.2.2.1]
      simp [l]
    have hX4 : (X g i=4 ↔ C.X4 i) := by
      rw [D.highX,Ne,hX3,sX4a,sX41]
      exact (C.stepX4 pr ra i).symm
    have sY4a : seen (fun k => W g k=4) i a ↔ a≤i ∧ C.W4 (i-a) := by
      unfold seen
      by_cases l : a≤i
      · simp only [(ih (i-a) (by omega)).2.2.2.2.2.2.2]
      simp [l]
    have sY41 : seen (fun k => Z g k=4) i 1 ↔ 1≤i ∧ C.Z4 (i-1) := by
      unfold seen
      by_cases l : 1≤i
      · simp only [(ih (i-1) (by omega)).2.2.2.2.2.2.1]
      simp [l]
    have hY4 : (Y g i=4 ↔ C.Y4 i) := by
      rw [D.highY,Ne,hY3,hX4,sY4a,sY41]
      exact (C.stepY4 pr ra i).symm
    have sZ41 : seen (fun k => W g k=4) i 1 ↔ 1≤i ∧ C.W4 (i-1) := by
      unfold seen
      by_cases l : 1≤i
      · simp only [(ih (i-1) (by omega)).2.2.2.2.2.2.2]
      simp [l]
    have sZ4r : seen (fun k => X g k=4) i r ↔ r≤i ∧ C.X4 (i-r) := by
      unfold seen
      by_cases l : r≤i
      · simp only [(ih (i-r) (by omega)).2.2.2.2.1]
      simp [l]
    have sZ4b : seen (fun k => X g k=4) i b ↔ b≤i ∧ C.X4 (i-b) := by
      unfold seen
      by_cases l : b≤i
      · simp only [(ih (i-b) (by omega)).2.2.2.2.1]
      simp [l]
    have hZ4 : (Z g i=4 ↔ C.Z4 i) := by
      rw [D.highZ,Ne,hZ3,hY4,sZ41,sZ4r,sZ4b]
      exact (C.stepZ4 pr ra i).symm
    have sW4r : seen (fun k => Y g k=4) i r ↔ r≤i ∧ C.Y4 (i-r) := by
      unfold seen
      by_cases l : r≤i
      · simp only [(ih (i-r) (by omega)).2.2.2.2.2.1]
      simp [l]
    have sW4b : seen (fun k => Y g k=4) i b ↔ b≤i ∧ C.Y4 (i-b) := by
      unfold seen
      by_cases l : b≤i
      · simp only [(ih (i-b) (by omega)).2.2.2.2.2.1]
      simp [l]
    have hW4 : (W g i=4 ↔ C.W4 i) := by
      rw [D.highW,Ne,hW3,hZ4,sW4r,sW4b]
      exact (C.stepW4 pr ra i).symm
    exact ⟨hX3,hY3,hZ3,hW3,hX4,hY4,hZ4,hW4⟩

theorem closeChart (C : Chart a r b) (ra : r<a) : False := by
  obtain ⟨n,h,m⟩ := C.returnPos
  obtain ⟨p,pos,per⟩ := D.cycle
  have rep := times (show From g p 0 from fun i _ => per i) (13*n) 8 (by omega)
  have low := (before D.toBoard D.ha (i:=0) D.ha.1).2.1
  have e : Y g (n*p)=4 := by
    unfold Y
    rw [Nat.add_comm,Nat.mul_comm n p,←Nat.mul_assoc,Nat.mul_comm 13 p,Nat.mul_assoc,rep]
    exact low
  have no := (D.grid C ra (n*p)).2.2.2.2.2.1.mp e
  have := Nat.mul_pos h pos
  unfold Chart.Y4 at no
  rw [m] at no
  omega

end TwoFour

theorem sixth (D : TwoFour S g a r b) : False := by
  rcases D.fit with ok | ⟨pr,ra,hr⟩
  · have ra := D.noFit ok
    have hr : b%(a+r+1)=r+1 ∨ b%(a+r+1)=r := by
      have := D.hr
      unfold Fit at ok;omega
    exact D.closeChart (regular D.hr ra D.rb hr) ra
  exact D.closeChart (Short.chart pr ra D.rb hr) ra
end ZSix
