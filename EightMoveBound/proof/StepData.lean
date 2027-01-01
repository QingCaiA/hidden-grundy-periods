import WindowTwo
namespace Residual
open PureGame Delay Seven ZSix
set_option maxHeartbeats 3500000
variable {S : Nat → Prop} {g : Nat → Nat} {a r b d i j : Nat}

structure Inv (g : Nat → Nat) (a r i : Nat) : Prop where
  dis : a+r≤i → ¬ (z g i ∧ z g (i-a-r))
  fall : 2*r≤i → z g (i-r-r) → ¬z g (i-r) → ¬z g i
  rise : 2*r≤i → ¬z g (i-r-r) → z g (i-r) → z g i
  down : a+2*r≤i → z g (i-a-r-r) → ¬z g (i-a-r) → z g i
  up : a+2*r≤i → ¬z g (i-r) → z g i → z g (i-a-r-r)
  edge : r≤i → z g (i-r) → ¬z g i → ¬z g (i-r+a)
  edge2 : a+3*r≤i → z g i → z g (i-a-r-r) → z g (i-a-r-r-r)

namespace Narrow
variable (D : Narrow S g a r b d)
include D

theorem relay (lo : b≤i) (hi : i<b+r) (k : z g (i-r)) :
    ¬z g (i-a-r) ∧ z g (i-r-r) := by
  have big := D.size;have da := D.da;have ar := D.large
  have f := D.reflect (i:=i-r) (j:=i+a-(b+d)) (by omega) (by omega) (by omega)
  have v := D.reverseXZ (i:=i-r) (by omega) (by omega)
  rw [show i-r-a=i-a-r by omega] at v
  have u := D.shifted (i:=i-r-r) (by omega)
  rw [show i-r-r+r=i-r by omega] at u
  unfold z at *
  have m : (i-r-r)%(2*(a+r))=i+2*a-(b+d) := by
    have j := D.key
    have eq : i-r-r+2*(a+r)=(i+2*a-(b+d))+(b+d) := by omega
    have t := congrArg (fun x => x%(2*(a+r))) eq
    rw [Nat.add_mod_right,Nat.add_mod _ (b+d),j,Nat.add_zero,Nat.mod_mod,
      Nat.mod_eq_of_lt (show i+2*a-(b+d)<2*(a+r) by omega)] at t
    exact t
  have c := D.zcap (i:=i-r-r) (by omega)
  have w := D.mismatch (i:=i-r-r) (by omega) (by omega)
  split at f <;> omega

theorem mid (lo : b≤i) (hi : i<b+r) :
    z g i ↔ z g (i-b) ∧ ¬z g (i-a-r) := by
  have big := D.size;have da := D.da;have ar := D.large
  have f := D.zZero i
  have w := D.wZero (i-b)
  have q := pairY D.toPlusTwo (i:=i) (by omega)
  have l := yzFront D.toPlusTwo (i:=i-r) (by omega) (by omega)
  have k := antiZ D.toPlusTwo (i:=i-r) (by omega) (by omega)
  rw [show i-r-a=i-a-r by omega] at l k
  have p := D.tailFit lo hi
  have := D.relay lo hi
  unfold y z at *
  omega

theorem flatP (lo : b+r≤i) (hi : i<b+2*r) : z g i ↔ z g (i-b-r) := by
  have big := D.size;have da := D.da;have ar := D.large
  have f := flat D.toPlusTwo (i:=i-b-r) (by omega) (by omega)
  rw [show i-b-r+r=i-b by omega] at f
  have t := pairZ D.toPlusTwo lo
  have m := D.yZero i
  have n := D.yZero (i-r)
  rw [show i-r-b=i-b-r by omega] at n
  unfold z y at *
  omega

theorem first (hi : i<a) : z g i := by
  have := D.ar
  unfold z
  rw [(D.earlyWord (by omega : i<r)).2.2.1,start hi]

theorem sep (i : Nat) : ¬(y g i ∧ z g i) := by
  have := (D.line i).2.2.2.2.2.1
  unfold z y
  omega

theorem openCase (hi : i<b+r) : Inv g a r i := by
  have big := D.size;have da := D.da;have ar := D.large
  have dis (i : Nat) (hi : i<b+r) : a+r≤i → ¬(z g i ∧ z g (i-a-r)) := by
    intro l
    by_cases s : i<b
    · have := antiZ D.toPlusTwo l s
      exact fun t => this.mp t.1 t.2
    exact fun t => ((D.mid (by omega) hi).mp t.1).2 t.2
  have h := dis i hi
  have triple (l : 2*r≤i) :
      (z g (i-r-r) ↔ z g (i-r)) ∨ (z g (i-r) ↔ z g i) := by
    by_cases s : i<b
    · rw [show i-r-r=i-2*r by omega]
      exact trip D.toPlusTwo (by omega) l s
    by_cases m : z g (i-r)
    · exact .inl (iff_of_true (D.relay (by omega) hi m).2 m)
    by_cases e : z g (i-r-r)
    · right
      have c := antiZ D.toPlusTwo (i:=i-r) (by omega) (by omega)
      rw [show i-r-a-r=i-a-r-r by omega] at c
      by_cases w : a+3*r≤i
      · have k := antiZ D.toPlusTwo (i:=i-r-r) (by omega) (by omega)
        rw [show i-r-r-a-r=i-a-r-2*r by omega] at k
        have t := trip D.toPlusTwo (i:=i-a-r) (by omega) (by omega) (by omega)
        have := h (by omega)
        grind only
      by_cases v : i<3*r
      · have u := flat D.toPlusTwo (i:=i-r-r) (by omega) (by omega)
        rw [show i-r-r+r=i-r by omega] at u
        exact False.elim (m (u.mpr e))
      have u := flat D.toPlusTwo (i:=i-a-r-r) (by omega) (by omega)
      rw [show i-a-r-r+r=i-a-r by omega] at u
      have := h (by omega)
      grind only
    exact .inl (iff_of_false e m)
  refine ⟨h,?_,?_,?_,?_,?_,?_⟩
  · intro l;have := triple l;grind only
  · intro l;have := triple l;grind only
  · intro l
    have t := antiZ D.toPlusTwo (i:=i-r) (by omega) (by omega)
    rw [show i-r-a-r=i-a-r-r by omega] at t
    by_cases s : i<b
    · have := antiZ D.toPlusTwo (i:=i) (by omega) s;grind only
    have := D.tailFit (by omega) hi
    have := D.mid (by omega) hi
    grind only
  · intro l
    have t := antiZ D.toPlusTwo (i:=i-r) (by omega) (by omega)
    rw [show i-r-a-r=i-a-r-r by omega] at t
    exact fun q _ => Classical.byContradiction fun n => q (t.mpr n)
  · intro l
    by_cases v : 2*r≤i
    · have t := dis (i-r+a) (by omega) (by omega)
      rw [show i-r+a-a-r=i-r-r by omega] at t
      have := triple v
      grind only
    have t := flat D.toPlusTwo (i:=i-r) (by omega) (by omega)
    rw [Nat.sub_add_cancel l] at t
    exact fun e k => False.elim (k (t.mpr e))
  intro l
  have t := trip D.toPlusTwo (i:=i-a-r) (by omega) (by omega) (by omega)
  rw [show i-a-r-2*r=i-a-r-r-r by omega] at t
  have := h (by omega)
  grind only
end Narrow
end Residual
