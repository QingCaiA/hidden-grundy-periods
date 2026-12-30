import Fifth
import ChartStep
namespace ZSix
open PureGame PureGame.Rigidity Delay Seven Oct
set_option maxHeartbeats 2500000
variable {S : Nat → Prop} {g : Nat → Nat} {a b r i j d : Nat}
namespace Mixed11
variable (D : Mixed11 S g a r b)
include D
theorem cutX3 (_l : i<b) : X g i=3 ↔ ¬((a≤i ∧ Z g (i-a)=3) ∨ (1≤i ∧ Y g (i-1)=3)) := by
  constructor
  · rintro e (⟨f,u⟩|⟨f,u⟩)
    · exact (D.nine D.ha (Nat.sub_add_cancel f)).1 (u.trans e.symm)
    exact (D.left D.short (by decide) (Nat.sub_add_cancel f)).1 (u.trans e.symm)
  intro no
  have t := D.line i
  have m := D.getX (i:=i) (k:=3) (by decide)
  omega

theorem cutY3 (l : i<b) : Y g i=3 ↔ ¬(X g i=3 ∨ (a≤i ∧ W g (i-a)=3) ∨ (1≤i ∧ Z g (i-1)=3)) := by
  constructor
  · rintro e (u|⟨f,u⟩|⟨f,u⟩)
    · exact (D.line i).2.2.2.2.1 (u.trans e.symm)
    · exact (D.nine D.ha (Nat.sub_add_cancel f)).2 (u.trans e.symm)
    exact (D.left D.short (by decide) (Nat.sub_add_cancel f)).2.1 (u.trans e.symm)
  intro no
  have t := D.line i
  have m := D.getY (i:=i) (k:=3) (by decide)
  omega

theorem cutZ3 (l : i<b) : Z g i=3 ↔ ¬(Y g i=3 ∨ (1≤i ∧ W g (i-1)=3) ∨ (r≤i ∧ X g (i-r)=3)) := by
  constructor
  · rintro e (u|⟨f,u⟩|⟨f,u⟩)
    · exact (D.line i).2.2.2.2.2.1 (u.trans e.symm)
    · exact (D.left D.short (by decide) (Nat.sub_add_cancel f)).2.2 (u.trans e.symm)
    exact (D.four D.su (Nat.sub_add_cancel f)).1 (u.trans e.symm)
  intro no
  have t := D.line i
  have m := D.getZ (i:=i) (k:=3) (by decide)
  omega

theorem cutW3 (l : i<b) : W g i=3 ↔ ¬(Z g i=3 ∨ (r≤i ∧ Y g (i-r)=3)) := by
  constructor
  · rintro e (u|⟨f,u⟩)
    · exact (D.line i).2.2.2.2.2.2 (u.trans e.symm)
    exact (D.four D.su (Nat.sub_add_cancel f)).2 (u.trans e.symm)
  intro no
  have t := D.line i
  have m := D.getW (i:=i) (k:=3) (by decide)
  omega

theorem cutX4 (_l : i<b) : X g i=4 ↔ X g i≠3 ∧ ¬((a≤i ∧ Z g (i-a)=4) ∨ (1≤i ∧ Y g (i-1)=4)) := by
  constructor
  · intro e;refine ⟨by omega,?_⟩
    rintro (⟨f,u⟩|⟨f,u⟩)
    · exact (D.nine D.ha (Nat.sub_add_cancel f)).1 (u.trans e.symm)
    exact (D.left D.short (by decide) (Nat.sub_add_cancel f)).1 (u.trans e.symm)
  intro no
  have t := D.line i
  have m := D.getX (i:=i) (k:=4) (by decide)
  omega

theorem cutY4 (l : i<b) : Y g i=4 ↔ Y g i≠3 ∧ ¬(X g i=4 ∨ (a≤i ∧ W g (i-a)=4) ∨ (1≤i ∧ Z g (i-1)=4)) := by
  constructor
  · intro e;refine ⟨by omega,?_⟩
    rintro (u|⟨f,u⟩|⟨f,u⟩)
    · exact (D.line i).2.2.2.2.1 (u.trans e.symm)
    · exact (D.nine D.ha (Nat.sub_add_cancel f)).2 (u.trans e.symm)
    exact (D.left D.short (by decide) (Nat.sub_add_cancel f)).2.1 (u.trans e.symm)
  intro no
  have t := D.line i
  have m := D.getY (i:=i) (k:=4) (by decide)
  omega

theorem cutZ4 (l : i<b) : Z g i=4 ↔ Z g i≠3 ∧ ¬(Y g i=4 ∨ (1≤i ∧ W g (i-1)=4) ∨ (r≤i ∧ X g (i-r)=4)) := by
  constructor
  · intro e;refine ⟨by omega,?_⟩
    rintro (u|⟨f,u⟩|⟨f,u⟩)
    · exact (D.line i).2.2.2.2.2.1 (u.trans e.symm)
    · exact (D.left D.short (by decide) (Nat.sub_add_cancel f)).2.2 (u.trans e.symm)
    exact (D.four D.su (Nat.sub_add_cancel f)).1 (u.trans e.symm)
  intro no
  have t := D.line i
  have m := D.getZ (i:=i) (k:=4) (by decide)
  omega

theorem cutW4 (l : i<b) : W g i=4 ↔ W g i≠3 ∧ ¬(Z g i=4 ∨ (r≤i ∧ Y g (i-r)=4)) := by
  constructor
  · intro e;refine ⟨by omega,?_⟩
    rintro (u|⟨f,u⟩)
    · exact (D.line i).2.2.2.2.2.2 (u.trans e.symm)
    exact (D.four D.su (Nat.sub_add_cancel f)).2 (u.trans e.symm)
  intro no
  have t := D.line i
  have m := D.getW (i:=i) (k:=4) (by decide)
  omega

theorem pre {B} (C : Chart a r B) (ra : r<a) (i) (l : i<b) (l' : i<B) :
    (X g i=3 ↔ C.X3 i) ∧
    (Y g i=3 ↔ C.Y3 i) ∧
    (Z g i=3 ↔ C.Z3 i) ∧
    (W g i=3 ↔ C.W3 i) ∧
    (X g i=4 ↔ C.X4 i) ∧
    (Y g i=4 ↔ C.Y4 i) ∧
    (Z g i=4 ↔ C.Z4 i) ∧
    (W g i=4 ↔ C.W4 i) := by
  have pr := D.hr
  induction i using Nat.strongRecOn with
  | ind i ih =>
    have sX3a : (a≤i ∧ Z g (i-a)=3) ↔ a≤i ∧ C.Z3 (i-a) := by
      by_cases l₀ : a≤i
      · simp only [(ih (i-a) (by omega) (by omega) (by omega)).2.2.1]
      simp [l₀]
    have sX31 : (1≤i ∧ Y g (i-1)=3) ↔ 1≤i ∧ C.Y3 (i-1) := by
      by_cases l₀ : 1≤i
      · simp only [(ih (i-1) (by omega) (by omega) (by omega)).2.1]
      simp [l₀]
    have hX3 : X g i=3 ↔ C.X3 i := by
      rw [D.cutX3 l,sX3a,sX31]
      have k := C.stepX3 pr ra i
      exact k.symm
    have sY3a : (a≤i ∧ W g (i-a)=3) ↔ a≤i ∧ C.W3 (i-a) := by
      by_cases l₀ : a≤i
      · simp only [(ih (i-a) (by omega) (by omega) (by omega)).2.2.2.1]
      simp [l₀]
    have sY31 : (1≤i ∧ Z g (i-1)=3) ↔ 1≤i ∧ C.Z3 (i-1) := by
      by_cases l₀ : 1≤i
      · simp only [(ih (i-1) (by omega) (by omega) (by omega)).2.2.1]
      simp [l₀]
    have hY3 : Y g i=3 ↔ C.Y3 i := by
      rw [D.cutY3 l,hX3,sY3a,sY31]
      have k := C.stepY3 pr ra i
      exact k.symm
    have sZ31 : (1≤i ∧ W g (i-1)=3) ↔ 1≤i ∧ C.W3 (i-1) := by
      by_cases l₀ : 1≤i
      · simp only [(ih (i-1) (by omega) (by omega) (by omega)).2.2.2.1]
      simp [l₀]
    have sZ3r : (r≤i ∧ X g (i-r)=3) ↔ r≤i ∧ C.X3 (i-r) := by
      by_cases l₀ : r≤i
      · simp only [(ih (i-r) (by omega) (by omega) (by omega)).1]
      simp [l₀]
    have hZ3 : Z g i=3 ↔ C.Z3 i := by
      rw [D.cutZ3 l,hY3,sZ31,sZ3r]
      have k := C.stepZ3 pr ra i
      simp only [Nat.not_le.mpr l',false_and,or_false] at k
      exact k.symm
    have sW3r : (r≤i ∧ Y g (i-r)=3) ↔ r≤i ∧ C.Y3 (i-r) := by
      by_cases l₀ : r≤i
      · simp only [(ih (i-r) (by omega) (by omega) (by omega)).2.1]
      simp [l₀]
    have hW3 : W g i=3 ↔ C.W3 i := by
      rw [D.cutW3 l,hZ3,sW3r]
      have k := C.stepW3 pr ra i
      simp only [Nat.not_le.mpr l',false_and,or_false] at k
      exact k.symm
    have sX4a : (a≤i ∧ Z g (i-a)=4) ↔ a≤i ∧ C.Z4 (i-a) := by
      by_cases l₀ : a≤i
      · simp only [(ih (i-a) (by omega) (by omega) (by omega)).2.2.2.2.2.2.1]
      simp [l₀]
    have sX41 : (1≤i ∧ Y g (i-1)=4) ↔ 1≤i ∧ C.Y4 (i-1) := by
      by_cases l₀ : 1≤i
      · simp only [(ih (i-1) (by omega) (by omega) (by omega)).2.2.2.2.2.1]
      simp [l₀]
    have hX4 : X g i=4 ↔ C.X4 i := by
      rw [D.cutX4 l,Ne,hX3,sX4a,sX41]
      have k := C.stepX4 pr ra i
      exact k.symm
    have sY4a : (a≤i ∧ W g (i-a)=4) ↔ a≤i ∧ C.W4 (i-a) := by
      by_cases l₀ : a≤i
      · simp only [(ih (i-a) (by omega) (by omega) (by omega)).2.2.2.2.2.2.2]
      simp [l₀]
    have sY41 : (1≤i ∧ Z g (i-1)=4) ↔ 1≤i ∧ C.Z4 (i-1) := by
      by_cases l₀ : 1≤i
      · simp only [(ih (i-1) (by omega) (by omega) (by omega)).2.2.2.2.2.2.1]
      simp [l₀]
    have hY4 : Y g i=4 ↔ C.Y4 i := by
      rw [D.cutY4 l,Ne,hY3,hX4,sY4a,sY41]
      have k := C.stepY4 pr ra i
      exact k.symm
    have sZ41 : (1≤i ∧ W g (i-1)=4) ↔ 1≤i ∧ C.W4 (i-1) := by
      by_cases l₀ : 1≤i
      · simp only [(ih (i-1) (by omega) (by omega) (by omega)).2.2.2.2.2.2.2]
      simp [l₀]
    have sZ4r : (r≤i ∧ X g (i-r)=4) ↔ r≤i ∧ C.X4 (i-r) := by
      by_cases l₀ : r≤i
      · simp only [(ih (i-r) (by omega) (by omega) (by omega)).2.2.2.2.1]
      simp [l₀]
    have hZ4 : Z g i=4 ↔ C.Z4 i := by
      rw [D.cutZ4 l,Ne,hZ3,hY4,sZ41,sZ4r]
      have k := C.stepZ4 pr ra i
      simp only [Nat.not_le.mpr l',false_and,or_false] at k
      exact k.symm
    have sW4r : (r≤i ∧ Y g (i-r)=4) ↔ r≤i ∧ C.Y4 (i-r) := by
      by_cases l₀ : r≤i
      · simp only [(ih (i-r) (by omega) (by omega) (by omega)).2.2.2.2.2.1]
      simp [l₀]
    have hW4 : W g i=4 ↔ C.W4 i := by
      rw [D.cutW4 l,Ne,hW3,hZ4,sW4r]
      have k := C.stepW4 pr ra i
      simp only [Nat.not_le.mpr l',false_and,or_false] at k
      exact k.symm
    exact ⟨hX3,hY3,hZ3,hW3,hX4,hY4,hZ4,hW4⟩

theorem bitsBefore (ra : r<a) (hi : i<b) :
    let m := i%(a+r+1)
    (X g i=3 ↔ m<a) ∧ (Y g i=3 ↔ a≤m ∧ m<a+r) ∧
    (Z g i=3 ↔ m<r) ∧ (W g i=3 ↔ r≤m ∧ m<a+r) ∧
    (Y g i=4 ↔ m<a ∧ (0<m ∨ i=0)) ∧ (W g i=4 ↔ m<r) := by
  let B := r+(a+r+1)*(b+1)
  have pr := D.hr
  have u := Nat.le_mul_of_pos_left (b+1) (show 0<a+r+1 by omega)
  have rb : r<B := by unfold B;omega
  have mod : B%(a+r+1)=r := by
    unfold B
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega : r<a+r+1)]
  let C := regular pr ra rb (.inr mod)
  obtain ⟨x,y,z,w,_,h,_,t⟩ := D.pre C ra i hi (by unfold B;omega)
  exact ⟨x,y,z,w,h,t⟩
end Mixed11
end ZSix
