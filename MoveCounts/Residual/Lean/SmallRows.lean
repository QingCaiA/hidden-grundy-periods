import SixCore
namespace ZSix
open PureGame PureGame.Rigidity Delay Seven Oct
set_option maxHeartbeats 2000000

structure TwoFour (S : Nat → Prop) (g : Nat → Nat) (a r b : Nat) : Prop extends Field S g where
  ha : Nine S a
  hr : 0<r
  rb : r<b
  ps : Pieces S eleven a (13*r+4) (13*b+4)

def seen (f : Nat → Prop) (i d : Nat) := d≤i ∧ f (i-d)

namespace TwoFour
variable {S : Nat → Prop} {g : Nat → Nat} {a b r i j : Nat}
variable (D : TwoFour S g a r b)
include D

theorem short : S (13*1-2) := (D.ps _).mpr (.inl (by decide))
theorem fu : S (13*r+4) := (D.ps _).mpr (.inr (.inr (.inl rfl)))
theorem fv : S (13*b+4) := (D.ps _).mpr (.inr (.inr (.inr rfl)))

theorem rowX (i) : X g i=3 ↔ ¬(seen (fun k => Z g k=3) i a ∨ seen (fun k => Y g k=3) i 1) := by
  unfold seen
  constructor
  · rintro h (⟨l,v⟩|⟨l,v⟩)
    · exact (D.nine D.ha (Nat.sub_add_cancel l)).1 (v.trans h.symm)
    exact (D.left D.short (by decide) (Nat.sub_add_cancel l)).1 (v.trans h.symm)
  intro no
  by_cases h : X g i=3
  · exact h
  have t := D.line i
  obtain ⟨j,c,s,ss,lv,e,z⟩ := D.reach (i:=i) (r:=6) (by decide) (Nat.le_refl 3)
    (show 3<X g i by omega)
  have u := (D.ps s).mp ss
  simp [eleven] at u
  have := D.ha.1;have := D.hr;have := D.rb
  unfold Live at lv
  have k : c=10 ∧ j=i-a ∧ a≤i ∨ c=8 ∧ j=i-1 ∧ 1≤i := by omega
  apply False.elim;apply no
  rcases k with ⟨rfl,rfl,l⟩|⟨rfl,rfl,l⟩
  · exact .inl ⟨l,z⟩
  exact .inr ⟨l,z⟩

theorem rowY (i) : Y g i=3 ↔ ¬(X g i=3 ∨ seen (fun k => W g k=3) i a ∨
    seen (fun k => Z g k=3) i 1) := by
  unfold seen
  constructor
  · rintro h (x|⟨l,v⟩|⟨l,v⟩)
    · exact (D.line _).2.2.2.2.1 (x.trans h.symm)
    · exact (D.nine D.ha (Nat.sub_add_cancel l)).2 (v.trans h.symm)
    exact (D.left D.short (by decide) (Nat.sub_add_cancel l)).2.1 (v.trans h.symm)
  intro no
  by_cases h : Y g i=3
  · exact h
  have t := D.line i
  obtain ⟨j,c,s,ss,lv,e,z⟩ := D.reach (i:=i) (r:=8) (by decide) (Nat.le_refl 3)
    (show 3<Y g i by omega)
  have u := (D.ps s).mp ss
  simp [eleven] at u
  have := D.ha.1;have := D.hr;have := D.rb
  unfold Live at lv
  have k : c=6 ∧ j=i ∨ c=12 ∧ j=i-a ∧ a≤i ∨ c=10 ∧ j=i-1 ∧ 1≤i := by omega
  apply False.elim;apply no
  rcases k with ⟨rfl,rfl⟩|⟨rfl,rfl,l⟩|⟨rfl,rfl,l⟩
  · exact .inl z
  · exact .inr (.inl ⟨l,z⟩)
  exact .inr (.inr ⟨l,z⟩)

theorem rowZ (i) : Z g i=3 ↔ ¬(Y g i=3 ∨ seen (fun k => W g k=3) i 1 ∨
    seen (fun k => X g k=3) i r ∨ seen (fun k => X g k=3) i b) := by
  unfold seen
  constructor
  · rintro h (x|⟨l,v⟩|⟨l,v⟩|⟨l,v⟩)
    · exact (D.line _).2.2.2.2.2.1 (x.trans h.symm)
    · exact (D.left D.short (by decide) (Nat.sub_add_cancel l)).2.2 (v.trans h.symm)
    · exact (D.four D.fu (Nat.sub_add_cancel l)).1 (v.trans h.symm)
    exact (D.four D.fv (Nat.sub_add_cancel l)).1 (v.trans h.symm)
  intro no
  by_cases h : Z g i=3
  · exact h
  have t := D.line i
  obtain ⟨j,c,s,ss,lv,e,z⟩ := D.reach (i:=i) (r:=10) (by decide) (Nat.le_refl 3)
    (show 3<Z g i by omega)
  have u := (D.ps s).mp ss
  simp [eleven] at u
  have := D.ha.1;have := D.hr;have := D.rb
  unfold Live at lv
  have k : c=8 ∧ j=i ∨ c=12 ∧ j=i-1 ∧ 1≤i ∨
      c=6 ∧ j=i-r ∧ r≤i ∨ c=6 ∧ j=i-b ∧ b≤i := by omega
  apply False.elim;apply no
  rcases k with ⟨rfl,rfl⟩|⟨rfl,rfl,l⟩|⟨rfl,rfl,l⟩|⟨rfl,rfl,l⟩
  · exact .inl z
  · exact .inr (.inl ⟨l,z⟩)
  · exact .inr (.inr (.inl ⟨l,z⟩))
  exact .inr (.inr (.inr ⟨l,z⟩))

theorem rowW (i) : W g i=3 ↔ ¬(Z g i=3 ∨ seen (fun k => Y g k=3) i r ∨
    seen (fun k => Y g k=3) i b) := by
  unfold seen
  constructor
  · rintro h (x|⟨l,v⟩|⟨l,v⟩)
    · exact (D.line _).2.2.2.2.2.2 (x.trans h.symm)
    · exact (D.four D.fu (Nat.sub_add_cancel l)).2 (v.trans h.symm)
    exact (D.four D.fv (Nat.sub_add_cancel l)).2 (v.trans h.symm)
  intro no
  by_cases h : W g i=3
  · exact h
  have t := D.line i
  obtain ⟨j,c,s,ss,lv,e,z⟩ := D.reach (i:=i) (r:=12) (by decide) (Nat.le_refl 3)
    (show 3<W g i by omega)
  have u := (D.ps s).mp ss
  simp [eleven] at u
  have := D.ha.1;have := D.hr;have := D.rb
  unfold Live at lv
  have k : c=10 ∧ j=i ∨ c=8 ∧ j=i-r ∧ r≤i ∨ c=8 ∧ j=i-b ∧ b≤i := by omega
  apply False.elim;apply no
  rcases k with ⟨rfl,rfl⟩|⟨rfl,rfl,l⟩|⟨rfl,rfl,l⟩
  · exact .inl z
  · exact .inr (.inl ⟨l,z⟩)
  exact .inr (.inr ⟨l,z⟩)
end TwoFour
end ZSix
