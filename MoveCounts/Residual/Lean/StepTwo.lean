import StepData
namespace Residual.Step
open PureGame Delay Seven ZSix
set_option maxHeartbeats 14000000
set_option maxRecDepth 6000
variable {S : Nat → Prop} {g : Nat → Nat} {a r b d i : Nat}
variable (D : Narrow S g a r b d)
include D

theorem advance (hi : b+r≤i) (ih : ∀ j, j<i → Inv g a r j) : Inv g a r i := by
  have big : 2*r+a<b := by have := D.da;have := D.size;omega
  have pa := D.ha.1
  have ar := D.large
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · -- dis
    have := pairY D.toPlusTwo (i:=(i))
    have := pairZ D.toPlusTwo (i:=(i))
    have := (ih (i-a) (by omega)).edge
    have := (ih (i-a) (by omega)).rise
    have := pairZ D.toPlusTwo (i:=(i-a))
    have := pairY D.toPlusTwo (i:=(i-r))
    have := pairZ D.toPlusTwo (i:=(i-r))
    have := D.blank (i:=(i-a-r))
    have := D.mid (i:=(i-a-r))
    have := pairZ D.toPlusTwo (i:=(i-a-r))
    have := pairY D.toPlusTwo (i:=(i-r-r))
    have := (ih (i-b) (by omega)).dis
    have := (ih (i-b) (by omega)).rise
    have := (ih (i-a-b) (by omega)).fall
    have := (ih (i-r-b) (by omega)).dis
    have := fun (h : (i-r-b)<r) => flat D.toPlusTwo h (by omega)
    clear ih D
    simp only [Nat.sub_sub, Nat.add_comm, Nat.add_left_comm] at *
    grind (splits := 60) only
  · -- fall
    have := pairZ D.toPlusTwo (i:=(i))
    have := D.mid (i:=(i-r))
    have := pairY D.toPlusTwo (i:=(i-r))
    have := pairZ D.toPlusTwo (i:=(i-r))
    have := D.blank (i:=(i-a-r))
    have := (ih (i-a-r) (by omega)).edge
    have := D.mid (i:=(i-a-r))
    have := (ih (i-r-r) (by omega)).dis
    have := pairY D.toPlusTwo (i:=(i-r-r))
    have := pairZ D.toPlusTwo (i:=(i-r-r))
    have := pairY D.toPlusTwo (i:=(i-a-r-r))
    have := pairZ D.toPlusTwo (i:=(i-a-r-r))
    have := pairY D.toPlusTwo (i:=(i-a-r-r-r))
    have := (ih (i-b) (by omega)).dis
    have := (ih (i-b) (by omega)).up
    have := fun (h : (i-r-b)<r) => flat D.toPlusTwo h (by omega)
    have := (ih (i-a-r-b) (by omega)).rise
    have := fun (_ : r+r+b≤i) => D.first (i:=(i-r-r-b))
    have := fun (_ : a+r+r+b≤i) => fun (h : (i-a-r-r-b)<r) => flat D.toPlusTwo h (by omega)
    clear ih D
    simp only [Nat.sub_sub, Nat.add_comm, Nat.add_left_comm] at *
    grind (splits := 60) only
  · -- rise
    have := pairY D.toPlusTwo (i:=(i))
    have := pairZ D.toPlusTwo (i:=(i))
    have := (ih (i-r) (by omega)).dis
    have := D.mid (i:=(i-r))
    have := (ih (i-r) (by omega)).up
    have := pairY D.toPlusTwo (i:=(i-r))
    have := pairZ D.toPlusTwo (i:=(i-r))
    have := (ih (i-a-r) (by omega)).fall
    have := D.blank (i:=(i-a-r-r-r))
    have := D.mid (i:=(i-a-r-r-r))
    have := pairZ D.toPlusTwo (i:=(i-a-r-r-r))
    have := D.sep (i-r-b)
    have := (ih (i-r-b) (by omega)).rise
    have := (ih (i-r-r-b) (by omega)).dis
    have := fun (_ : r+r+b≤i) => fun (h : (i-r-r-b)<r) => flat D.toPlusTwo h (by omega)
    have := (ih (i-r-r-r-b) (by omega)).dis
    clear ih D
    simp only [Nat.sub_sub, Nat.add_comm, Nat.add_left_comm] at *
    grind (splits := 60) only
  · -- down
    have := pairY D.toPlusTwo (i:=(i))
    have := pairZ D.toPlusTwo (i:=(i))
    have := (ih (i-a) (by omega)).fall
    have := D.flatP (i:=(i-a))
    have := pairY D.toPlusTwo (i:=(i-r))
    have := D.flatP (i:=(i-a-r))
    have := pairY D.toPlusTwo (i:=(i-a-r))
    have := pairZ D.toPlusTwo (i:=(i-a-r))
    have := D.mid (i:=(i-a-r-r))
    have := pairZ D.toPlusTwo (i:=(i-a-r-r))
    have := antiZ D.toPlusTwo (i:=(i-b))
    have := (ih (i-b) (by omega)).down
    have := (ih (i-r-b) (by omega)).down
    have := D.first (i:=(i-r-b))
    clear ih D
    simp only [Nat.sub_sub, Nat.add_comm, Nat.add_left_comm] at *
    grind (splits := 60) only
  · -- up
    have := D.flatP (i:=(i))
    have := pairZ D.toPlusTwo (i:=(i))
    have := D.mid (i:=(i-r))
    have := pairZ D.toPlusTwo (i:=(i-r))
    have := pairY D.toPlusTwo (i:=(i-r-r))
    have := pairY D.toPlusTwo (i:=(i-a-r-r))
    have := pairZ D.toPlusTwo (i:=(i-a-r-r))
    have := pairY D.toPlusTwo (i:=(i-a-r-r-r))
    have := (ih (i-b) (by omega)).dis
    have := (ih (i-b) (by omega)).up
    have := (ih (i-a-r-b) (by omega)).rise
    have := fun (_ : r+r+b≤i) => D.first (i:=(i-r-r-b))
    have := fun (_ : a+r+r+b≤i) => fun (h : (i-a-r-r-b)<r) => flat D.toPlusTwo h (by omega)
    clear ih D
    simp only [Nat.sub_sub, Nat.add_comm, Nat.add_left_comm] at *
    grind (splits := 60) only
  · -- edge
    have := pairY D.toPlusTwo (i:=(i))
    have := pairZ D.toPlusTwo (i:=(i))
    have := (ih (i-r+a) (by omega)).dis
    have := pairZ D.toPlusTwo (i:=(i-r+a))
    have := (ih (i-r) (by omega)).dis
    have := D.mid (i:=(i-r))
    have := (ih (i-r) (by omega)).up
    have := pairY D.toPlusTwo (i:=(i-r))
    have := pairZ D.toPlusTwo (i:=(i-r))
    have := (ih (i-a-r) (by omega)).fall
    have := (ih (i-r-b+a) (by omega)).dis
    have := (ih (i-r-b) (by omega)).edge
    have := D.sep (i-r-b)
    clear ih D
    simp only [Nat.sub_sub, Nat.add_comm, Nat.add_left_comm] at *
    grind (splits := 60) only
  · -- edge2
    have := pairZ D.toPlusTwo (i:=(i))
    have := pairY D.toPlusTwo (i:=(i-r))
    have := D.blank (i:=(i-a-r))
    have := D.flatP (i:=(i-a-r))
    have := D.mid (i:=(i-a-r))
    have := (ih (i-a-r) (by omega)).rise
    have := pairZ D.toPlusTwo (i:=(i-a-r))
    have := D.blank (i:=(i-a-r-r))
    have := pairZ D.toPlusTwo (i:=(i-a-r-r))
    have := (ih (i-b) (by omega)).dis
    have := (ih (i-r-b) (by omega)).dis
    have := fun (h : (i-r-b)<r) => flat D.toPlusTwo h (by omega)
    have := (ih (i-a-r-b) (by omega)).fall
    clear ih D
    simp only [Nat.sub_sub, Nat.add_comm, Nat.add_left_comm] at *
    grind (splits := 60) only

theorem invariant (i : Nat) : Inv g a r i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases h : i<b+r
    · exact D.openCase h
    exact advance D (by omega) ih
end Residual.Step
