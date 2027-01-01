import Joint
noncomputable section
namespace Residual
open PureGame Delay Seven ZSix
set_option maxHeartbeats 3000000
variable {S : Nat → Prop} {g : Nat → Nat} {a r b i j : Nat}

abbrev z (g : Nat → Nat) (i : Nat) := Z g i = 3
abbrev y (g : Nat → Nat) (i : Nat) := Y g i = 3
abbrev Plan (S g a r b) := PlusTwo S g a r b (13*b-2)

variable (D : Plan S g a r b)
include D
theorem links (i : Nat) (h : y g i) : a ≤ i ∧ z g (i-a) := by
  have pa := D.ha.1
  have pb := D.hb
  induction i using Nat.strongRecOn with
  | ind i ih =>
    have q := (D.yZero i).mp h
    have l := D.xZero i
    by_cases p : a≤i ∧ Z g (i-a)=3
    · exact p
    have u : b≤i ∧ Y g (i-b)=3 := by omega
    obtain ⟨v,w⟩ := ih (i-b) (by omega) u.2
    have t := D.wZero (i-a)
    have m := D.zZero (i-a)
    have j := D.yZero (i-a)
    have n := (D.line (i-a-r)).2.2.2.2.2.1
    have o := (D.line (i-a-b)).2.2.2.2.2.2
    rw [show i-b-a=i-a-b by omega] at w
    unfold z at w
    omega

theorem pairY (hi : a+r≤i) :
    y g i ↔ z g (i-a) ∧ (z g (i-a-r) ∨ (b+r≤i ∧ y g (i-r-b))) ∧
      ¬(b≤i ∧ z g (i-b)) := by
  have x := D.xZero i
  have xr := D.xZero (i-r)
  rw [show i-r-a=i-a-r by omega] at xr
  have w := D.wZero (i-a)
  have k := D.yZero i
  have t := links D i
  unfold y z at *
  omega

theorem pairZ (hi : b+r≤i) :
    z g i ↔ ¬ y g i ∧ ¬ y g (i-r) ∧ (z g (i-b) ∨ z g (i-b-r)) := by
  have h := D.zZero i
  have k := D.wZero (i-b)
  unfold z y
  omega

theorem yzFront (lo : a+r≤i) (hi : i<b) :
    y g i ↔ z g (i-a) ∧ z g (i-a-r) := by
  rw [pairY D lo]
  simp [Nat.not_le_of_gt hi,show ¬b+r≤i by omega]

theorem antiZ (lo : a+r≤i) (hi : i<b) :
    z g i ↔ ¬ z g (i-a-r) := by
  have h := D.anti (i:=i-a-r) (by omega)
  rw [show i-a-r+a+r=i by omega] at h
  have := D.zcap hi
  unfold z
  omega

theorem flat (lt : i<r) (hi : i+r<b) : z g (i+r) ↔ z g i := by
  unfold z
  rw [D.shifted hi,(D.earlyWord lt).1,(D.earlyWord lt).2.2.1]

theorem trip (ar : a<r) (lo : 2*r≤i) (hi : i<b) :
    (z g (i-2*r) ↔ z g (i-r)) ∨ (z g (i-r) ↔ z g i) := by
  have pr := D.hr
  have pa := D.ha.1
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases l : i-2*r<r
    · have t := flat D l (by omega)
      rw [show i-2*r+r=i-r by omega] at t
      exact .inl t.symm
    by_cases u : i-2*r<a+r
    · right
      have e := D.shifted (i:=i-2*r) (by omega)
      have f := D.shifted (i:=i-r) (by omega)
      rw [show i-2*r+r=i-r by omega,D.initialX (by omega) u] at e
      rw [show i-r+r=i by omega] at f
      have q := D.anti (i:=i-2*r-a) (by omega)
      rw [show i-2*r-a+a+r=i-r by omega] at q
      have h := D.initialX (i:=i-2*r-a) (by omega) (by omega)
      have s := swap pa (i-2*r-a)
      rw [show i-2*r-a+a=i-2*r by omega] at s
      have := bits a (i-2*r-a)
      unfold z
      omega
    have j := ih (i-a-r) (by omega) (by omega) (by omega)
    have u1 := antiZ D (i:=i) (by omega) hi
    have u2 := antiZ D (i:=i-r) (by omega) (by omega)
    have u3 := antiZ D (i:=i-2*r) (by omega) (by omega)
    rw [show i-r-a-r=i-a-r-r by omega] at u2
    rw [show i-2*r-a-r=i-a-r-2*r by omega] at u3
    exact j.imp (fun q => u3.trans ((not_congr q).trans u2.symm))
      (fun q => u2.trans ((not_congr q).trans u1.symm))
end Residual
