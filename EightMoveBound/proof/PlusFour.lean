import SixCore
namespace ZSix
open PureGame PureGame.Rigidity Delay Seven Oct
set_option maxHeartbeats 2400000
variable {S : Nat → Prop} {g : Nat → Nat} {a b r v i : Nat}

structure Plus (S : Nat → Prop) (g : Nat → Nat) (a r b v : Nat) : Prop extends Field S g where
  ha : Nine S a
  hr : 0<r
  hb : a<b
  ps : Pieces S ten a (13*r+4) v
  tag : v=13*b-4 ∨ v=13*b-2

namespace Plus
variable (D : Plus S g a r b v)
include D

theorem su : S (13*r+4) := (D.ps _).mpr (.inr (.inr (.inl rfl)))
theorem sv : S v := (D.ps _).mpr (.inr (.inr (.inr rfl)))
theorem small : Thin S :=
  thin D.ps D.ha.1 (by have := D.tag;have := D.hb;omega)

theorem firstX (hi : i<b) (h : 3<X g i) : a≤i ∧ Z g (i-a)=3 := by
  obtain ⟨j,c,s,ss,l,e,z⟩ := D.reach (i:=i) (r:=6) (by decide) (Nat.le_refl 3) h
  have := D.ha.1;have := D.hr;have := D.tag
  have u := (D.ps s).mp ss
  simp [ten] at u
  unfold Live at l
  have t : c=10 ∧ j=i-a ∧ a≤i := by omega
  rw [t.1,t.2.1] at z
  exact ⟨t.2.2,z⟩

theorem firstY (hi : i<b) {k} (hk : 3≤k) (h : k<Y g i) :
    X g i=k ∨ (a≤i ∧ W g (i-a)=k) := by
  obtain ⟨j,c,s,ss,l,e,z⟩ := D.reach (i:=i) (r:=8) (by decide) hk h
  have := D.ha.1;have := D.hr;have := D.tag
  have u := (D.ps s).mp ss
  simp [ten] at u
  unfold Live at l
  have t : (c=6 ∧ j=i) ∨ (c=12 ∧ j=i-a ∧ a≤i) := by omega
  rcases t with ⟨rfl,rfl⟩|⟨rfl,rfl,h⟩
  · exact .inl z
  exact .inr ⟨h,z⟩

theorem firstZ (hi : i<b) {k} (hk : 3≤k) (h : k<Z g i) :
    Y g i=k ∨ (r≤i ∧ X g (i-r)=k) := by
  obtain ⟨j,c,s,ss,l,e,z⟩ := D.reach (i:=i) (r:=10) (by decide) hk h
  have := D.ha.1;have := D.hr;have := D.tag
  have u := (D.ps s).mp ss
  simp [ten] at u
  unfold Live at l
  have t : (c=8 ∧ j=i) ∨ (c=6 ∧ j=i-r ∧ r≤i) := by omega
  rcases t with ⟨rfl,rfl⟩|⟨rfl,rfl,h⟩
  · exact .inl z
  exact .inr ⟨h,z⟩

theorem lastW {k} (hk : 3≤k) (h : k<W g i) :
    Z g i=k ∨ (r≤i ∧ Y g (i-r)=k) := by
  obtain ⟨j,c,s,ss,l,e,z⟩ := D.reach (i:=i) (r:=12) (by decide) hk h
  have := D.ha.1;have := D.hr;have := D.tag;have := D.hb
  have u := (D.ps s).mp ss
  simp [ten] at u
  unfold Live at l
  have t : (c=10 ∧ j=i) ∨ (c=8 ∧ j=i-r ∧ r≤i) := by omega
  rcases t with ⟨rfl,rfl⟩|⟨rfl,rfl,h⟩
  · exact .inl z
  exact .inr ⟨h,z⟩

theorem startPair (hi : i<b) (hx : X g i≠3) : Y g i=3 := by
  have t := D.line i
  obtain ⟨ai,zi⟩ := D.firstX hi (by omega)
  have := D.line (i-a)
  by_cases y : Y g i=3
  · exact y
  have := D.firstY hi (Nat.le_refl 3) (by omega)
  omega

theorem startZ (hi : i<b) (hz : Z g i=3) : X g i=3 := by
  have e := D.startPair hi
  have := D.line i
  by_cases h : X g i=3
  · exact h
  have := e h;omega

/-- Two columns at distance r cannot both be displaced. -/
theorem adjacent (hi : i<b) (ri : r≤i) (hx : X g i≠3) : X g (i-r)=3 := by
  have := D.line i
  have := D.line (i-r)
  by_cases eq : X g (i-r)=3
  · exact eq
  obtain ⟨_,z⟩ := D.firstX hi (by omega)
  obtain ⟨_,z'⟩ := D.firstX (i:=i-r) (by omega) (by omega)
  have c := D.startZ (by omega) z'
  have n := D.four D.su (i:=i-r-a) (j:=i-a) (by omega)
  omega

theorem lastPair (hi : i<b) (hz : Z g i≠3) : W g i=3 := by
  have t := D.line i
  by_cases h : W g i=3
  · exact h
  rcases D.lastW (i:=i) (Nat.le_refl 3) (by omega) with l|⟨ri,y⟩
  · omega
  have := D.line (i-r)
  rcases D.firstZ hi (Nat.le_refl 3) (by omega) with k|k
  · have := D.adjacent hi ri (by omega)
    omega
  omega

theorem pair (hi : i<b) : (X g i=3 ∧ Y g i=4) ∨ (X g i=4 ∧ Y g i=3) := by
  have t := D.line i
  by_cases hx : X g i=3
  · left
    refine ⟨hx,?_⟩
    by_cases h : Y g i≤4
    · omega
    rcases D.firstY hi (k:=4) (by decide) (by omega) with h|⟨ai,w⟩
    · omega
    have := D.nine D.ha (i:=i-a) (j:=i) (by omega)
    have := D.lastPair (i:=i-a) (by omega) (by omega)
    omega
  right
  have y := D.startPair hi hx
  by_cases h : X g i≤4
  · omega
  obtain ⟨j,c,s,ss,l,e,z⟩ := D.reach (i:=i) (r:=6) (by decide) (show 3≤4 by decide)
    (show 4<X g i from by omega)
  have := D.ha.1;have := D.hr;have := D.tag
  have u := (D.ps s).mp ss
  simp [ten] at u
  unfold Live at l
  have t' : c=10 ∧ j=i-a ∧ a≤i := by omega
  rw [t'.1,t'.2.1] at z
  have hz := (D.firstX hi (by omega)).2
  exact False.elim ((show (4:Nat)≠3 by decide) (z.symm.trans hz))

end Plus

theorem third (D : Plus S g a r b (13*b-4)) : Pure g (13*(b+r)) := by
  have pa := D.ha.1;have hr := D.hr;have hb := D.hb
  apply sumClose D.toField D.ha D.ps (by omega) (by omega) (by omega) hb
  intro i low high
  let j := i-r
  have e : j+r=i := by unfold j;omega
  have far := D.four D.su e
  rcases D.pair (i:=j) (by omega) with h|h
  · omega
  exact False.elim (forbidSecond (b:=b) (d:=b-j) D.toBoard D.ha D.small D.sv
    (by omega) (by omega) (by omega) h.1 h.2)
end ZSix
