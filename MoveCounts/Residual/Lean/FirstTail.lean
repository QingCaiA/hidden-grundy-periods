import FirstGap
namespace FirstMask
open PureGame Delay Seven ZSix Residual
set_option maxHeartbeats 3000000
variable {S : Nat → Prop} {g : Nat → Nat} {a r b i j : Nat}

structure Long (S : Nat → Prop) (g : Nat → Nat) (a r b : Nat) : Prop extends
    PlusTwo S g a r b (13*b-4) where
  ar : a<r
  big : 3*(a+r)≤b
  rem : b%(2*(a+r))=a+r

namespace Long
variable (D : Long S g a r b)
include D

theorem rect (lo : b≤i) :
    y g i ↔ (z g (i-a) ∧ b+r≤i ∧ z g (i-b-r)) ∨ (z g (i-b) ∧ z g (i-a-r)) := by
  have u := D.baseX i
  have v := D.baseX (i-r)
  rw [show i-r-a=i-a-r by omega,show i-r-b=i-b-r by omega] at v
  have s := D.baseW (i-a)
  have t := D.baseW (i-b)
  have e := D.baseY i
  have l := D.big
  unfold y z
  omega

theorem chain (lo : r≤i) : z g i ↔ ¬y g i ∧ ¬y g (i-r) := by
  unfold z y
  rw [D.baseZ];simp [lo]

theorem front (hi : i<b) : y g i ↔ ¬x g i ∧ ¬z g i := by
  have t := D.parityY hi
  have := D.xcap hi;have := D.zcap hi
  unfold x z y
  omega

theorem stepR (lt : i+r<b) : z g (i+r) ↔ x g i := by
  unfold z x;rw [D.shifted lt]

theorem stepA (lo : a≤i) (lt : i<b) : z g (i-a) ↔ ¬x g i := by
  have t := D.reverseXZ lo lt
  have := D.xcap lt
  unfold z x;omega

theorem flip (lt : i+(a+r)<b) : z g (i+(a+r)) ↔ ¬z g i := by
  have e := D.anti (i:=i) (by omega)
  have := D.zcap lt
  rw [←Nat.add_assoc] at this ⊢
  unfold z
  omega

theorem copy (lt : i<a+r) :
    (z g (b-(a+r)+i) ↔ z g i) ∧ (x g (b-(a+r)+i) ↔ x g i) ∧
    (y g (b-(a+r)+i) ↔ y g i) := by
  have l := D.big
  have h : (b-(a+r)+i)%(2*(a+r))=i := by
    have w := Schedule.move (show 0<2*(a+r) by omega) (show a+r≤b by omega)
    rw [D.rem,Nat.mod_eq_of_lt (by omega : a+r<2*(a+r))] at w
    have := Nat.mod_lt (b-(a+r)) (show 0<2*(a+r) by omega)
    have v : (b-(a+r))%(2*(a+r))=0 := by omega
    rw [Nat.add_mod,v,Nat.zero_add,Nat.mod_mod,Nat.mod_eq_of_lt (by omega : i<2*(a+r))]
  have f := D.reduceMod (i:=b-(a+r)+i) (by omega)
  rw [h] at f
  rw [D.front (by omega : b-(a+r)+i<b),D.front (by omega : i<b)]
  unfold z x
  rw [f.1,f.2]
  simp

theorem overY (lt : i<a+r) : y g (b+i) ↔ z g i := by
  have pa := D.ha.1;have l := D.big
  have t := D.rect (i:=b+i) (by omega)
  rw [Nat.add_sub_cancel_left,show b+i-a-r=b-(a+r)+i by omega,(D.copy lt).1] at t
  by_cases m : i<r
  · rw [t];simp [show ¬b+r≤b+i by omega]
  have u := D.block (i:=i) (by omega) lt
  rw [ite_eq_right m] at u
  exact iff_of_true (t.mpr (.inr ⟨u.2,u.2⟩)) u.2

theorem overZ (lt : i<r) : z g (b+i) ↔ ¬ z g i := by
  have pa := D.ha.1;have l := D.big
  rw [D.chain (by omega),D.overY (by omega),show b+i-r=b-(a+r)+(a+i) by omega,
    (D.copy (by omega : a+i<a+r)).2.2,D.front (by omega : a+i<b)]
  have t := D.stepA (i:=a+i) (by omega) (by omega)
  rw [Nat.add_sub_cancel_left] at t
  grind only

theorem mirror (lt : i<a+r) :
    (y g (b+r+i) ↔ x g i) ∧ (z g (b+r+i) ↔ y g i) := by
  have pa := D.ha.1;have l := D.big
  induction i using Nat.strongRecOn with
  | ind i ih =>
    have u := D.rect (i:=b+r+i) (by omega)
    rw [show b+r+i-b-r=i by omega,show b+r+i-b=i+r by omega,
      show b+r+i-a-r=b+i-a by omega,D.stepR (by omega)] at u
    have t : z g (b+i-a) ↔ x g i := by
      by_cases h : i<a
      · rw [show b+i-a=b-(a+r)+(i+r) by omega,(D.copy (by omega : i+r<a+r)).1,
          D.stepR (by omega)]
      rw [show b+i-a=b+(i-a) by omega,D.overZ (by omega),
        D.stepA (i:=i) (by omega) (by omega)]
      simp
    have k : z g (b+r+i-a) → x g i := by
      by_cases h : i<a
      · exact fun _ => (before D.toBoard D.ha h).1
      rw [show b+r+i-a=b+r+(i-a) by omega,(ih (i-a) (by omega) (by omega)).2,
        D.front (by omega : i-a<b)]
      have := D.stepA (i:=i) (by omega) (by omega)
      grind only
    have e : y g (b+r+i) ↔ x g i := by
      rw [u,t]
      exact ⟨fun f => f.elim (fun q => k q.1) And.left,fun f => .inr ⟨f,f⟩⟩
    refine ⟨e,?_⟩
    rw [D.chain (by omega),e,show b+r+i-r=b+i by omega,D.overY lt,
      D.front (by omega : i<b)]
end Long
end FirstMask
