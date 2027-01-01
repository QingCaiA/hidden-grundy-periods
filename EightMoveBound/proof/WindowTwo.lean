import StarPair
namespace Residual
open PureGame Delay Seven ZSix
set_option maxHeartbeats 3500000
variable {S : Nat → Prop} {g : Nat → Nat} {a r b d i j e : Nat}

theorem midPhase {u v w : Nat} (pa : 0<a) (l : u≤v) (h : v≤w) (m : w<u+a)
    (f : phase a u=3) (t : phase a w=3) : phase a v=3 := by
  have l1 := Nat.div_le_div_right (c:=a) l
  have h1 := Nat.div_le_div_right (c:=a) h
  have k := Nat.div_le_div_right (c:=a) (Nat.le_of_lt m)
  rw [Nat.add_div_right _ pa] at k
  unfold phase at *
  split at f <;> split at t <;> split <;> omega

structure Narrow (S : Nat → Prop) (g : Nat → Nat) (a r b d : Nat) : Prop extends
    PlusTwo S g a r b (13*b-2) where
  ar : a<r
  pd : 0<d
  da : d<a
  key : (b+d)%(2*(a+r))=0
  miss : ¬Band g a b

namespace Narrow
variable (D : Narrow S g a r b d)
include D
theorem size : 2*(a+r) ≤ b+d := by
  have := D.key
  have := D.hr
  have := D.hb
  by_cases h : b+d<2*(a+r)
  · rw [Nat.mod_eq_of_lt h] at *;omega
  omega

theorem reflect (hi : i<b) (hj : j<a+r) (eq : i+(a+r)=b+d+j) :
    X g i+phase a j=7 ∧ Z g i+(if j<r then phase a j else 3)=7 := by
  have ar := D.ar
  have da := D.da
  have big := D.size
  have m : i%(2*(a+r))=j+a+r := by
    have q := D.key
    have k : (i+2*(a+r))%(2*(a+r))=(j+a+r+(b+d))%(2*(a+r)) := by
      rw [show i+2*(a+r)=j+a+r+(b+d) by omega]
    rw [Nat.add_mod_right,Nat.add_mod _ (b+d),q,Nat.add_zero,Nat.mod_mod,
      Nat.mod_eq_of_lt (show j+a+r<2*(a+r) by omega)] at k
    exact k
  have w := D.reduceMod hi
  rw [m] at w
  have l := Nat.mod_le i (2*(a+r))
  rw [m] at l
  have h := D.anti (i:=j) (by omega)
  have t := D.block (i:=j) (by omega) hj
  omega

theorem blank (hi : i<b) (lo : b≤i+a) : ¬z g i := by
  have ar := D.ar
  have da := D.da
  have big := D.size
  have f := D.reflect (j:=i+a+r-(b+d)) hi (by omega) (by omega)
  have e := D.endX rfl hi lo
  unfold z
  split at f <;> omega

theorem finalPhase (u : Nat) (lu : r-d≤u) (hu : u<r) : phase a u=3 := by
  have ar := D.ar
  have da := D.da
  have big := D.size
  let k := b+d+u-(a+r)
  have h : k<b := by unfold k;omega
  have v := D.reflect (i:=k) (j:=u) h (by omega) (by unfold k;omega)
  rw [ite_eq_left hu] at v
  have f := D.blank h (by unfold k;omega)
  have := bits a u
  unfold z at f
  omega

theorem large : 2*a<r := by
  have ar := D.ar
  have pd := D.pd
  have pa := D.ha.1
  have h := D.finalPhase (r-1) (by omega) (by omega)
  by_cases q : 2*a<r
  · exact q
  have s := swap pa (r-1-a)
  rw [show r-1-a+a=r-1 by omega,start (by omega : r-1-a<a)] at s
  omega

theorem root : X g (b-1)=3 := by
  have pa := D.ha.1
  have ar := D.large
  have da := D.da
  have big := D.size
  have no : ∃ i, i<b ∧ b≤i+a ∧ X g i=3 := by
    apply Classical.byContradiction
    intro n
    exact D.miss fun i h l => (D.xcap h).resolve_left (fun u => n ⟨i,h,l,u⟩)
  obtain ⟨i,h,l,f⟩ := no
  let u := i+r-(b+d)
  have p := D.reflect (j:=u+a) h (by unfold u;omega) (by unfold u;omega)
  have v := D.blank h l
  unfold z at v
  have uu : r≤u+a := by
    by_cases t : u+a<r
    · rw [ite_eq_left t] at p;omega
    omega
  have s := swap pa u
  have t := bits a u
  have pd := D.pd
  have endp := D.finalPhase (r-1) (by omega) (by omega)
  have j := midPhase (v:=r-d-1) pa (by unfold u;omega : u≤r-d-1) (by omega)
    (by omega) (by omega) endp
  have w := D.reflect (i:=b-1) (j:=r-d-1+a) (by omega) (by omega) (by omega)
  rw [swap pa,j] at w
  omega

theorem tailFit (hi : b≤i) (up : i<b+r) (h : ¬z g (i-a-r))
    (k : ¬z g (i-r)) : z g (i-b) := by
  have pa := D.ha.1
  have ar := D.large
  have da := D.da
  have pd := D.pd
  have big := D.size
  let j := i+a-(b+d)
  have c := D.reflect (i:=i-r) (j:=j) (by omega) (by unfold j;omega) (by unfold j;omega)
  have v := D.reverseXZ (i:=i-r) (by omega) (by omega)
  rw [show i-r-a=i-a-r by omega] at v
  have fx := D.xcap (i:=i-r) (by omega)
  have fz := D.zcap (i:=i-a-r) (by omega)
  unfold z at h k ⊢
  have x : X g (i-r)=3 := by omega
  have u : r≤j := by
    by_cases l : j<r
    · rw [ite_eq_left l] at c;omega
    omega
  have s := swap pa (j-a)
  rw [show j-a+a=j by omega] at s
  have t := bits a (j-a)
  rw [(D.earlyWord (show i-b<r by omega)).2.2.1]
  exact midPhase pa (by unfold j;omega : j-a≤i-b) (by omega) (by omega) (by omega)
    (D.finalPhase (r-1) (by omega) (by omega))
end Narrow
end Residual
