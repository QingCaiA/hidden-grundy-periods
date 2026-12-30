import Sixth
namespace ZSix
open PureGame PureGame.Rigidity Delay Seven Oct Schedule
set_option maxHeartbeats 2200000
variable {S : Nat → Prop} {g : Nat → Nat} {a b r i j : Nat}
namespace TwoFour
variable (D : TwoFour S g a r b)
include D
theorem highX (i) : X g i=4 ↔ X g i≠3 ∧ ¬(seen (fun k => Z g k=4) i a ∨ seen (fun k => Y g k=4) i 1) := by
  unfold seen
  constructor
  · intro h
    refine ⟨by omega,?_⟩
    rintro (⟨l,v⟩|⟨l,v⟩)
    · exact (D.nine D.ha (Nat.sub_add_cancel l)).1 (v.trans h.symm)
    exact (D.left D.short (by decide) (Nat.sub_add_cancel l)).1 (v.trans h.symm)
  rintro ⟨low,no⟩
  by_cases h : X g i=4
  · exact h
  have t := D.line i
  obtain ⟨j,c,s,ss,lv,e,z⟩ := D.reach (i:=i) (r:=6) (by decide) (show 3≤4 by decide)
    (show 4<X g i by omega)
  have u := (D.ps s).mp ss
  simp [eleven] at u
  have := D.ha.1;have := D.hr;have := D.rb
  unfold Live at lv
  have k : c=10 ∧ j=i-a ∧ a≤i ∨ c=8 ∧ j=i-1 ∧ 1≤i := by omega
  apply False.elim;apply no
  rcases k with ⟨rfl,rfl,l⟩|⟨rfl,rfl,l⟩
  · exact .inl ⟨l,z⟩
  exact .inr ⟨l,z⟩

theorem highY (i) : Y g i=4 ↔ Y g i≠3 ∧ ¬(X g i=4 ∨ seen (fun k => W g k=4) i a ∨
    seen (fun k => Z g k=4) i 1) := by
  unfold seen
  constructor
  · intro h
    refine ⟨by omega,?_⟩
    rintro (x|⟨l,v⟩|⟨l,v⟩)
    · exact (D.line _).2.2.2.2.1 (x.trans h.symm)
    · exact (D.nine D.ha (Nat.sub_add_cancel l)).2 (v.trans h.symm)
    exact (D.left D.short (by decide) (Nat.sub_add_cancel l)).2.1 (v.trans h.symm)
  rintro ⟨low,no⟩
  by_cases h : Y g i=4
  · exact h
  have t := D.line i
  obtain ⟨j,c,s,ss,lv,e,z⟩ := D.reach (i:=i) (r:=8) (by decide) (show 3≤4 by decide)
    (show 4<Y g i by omega)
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

theorem highZ (i) : Z g i=4 ↔ Z g i≠3 ∧ ¬(Y g i=4 ∨ seen (fun k => W g k=4) i 1 ∨
    seen (fun k => X g k=4) i r ∨ seen (fun k => X g k=4) i b) := by
  unfold seen
  constructor
  · intro h
    refine ⟨by omega,?_⟩
    rintro (x|⟨l,v⟩|⟨l,v⟩|⟨l,v⟩)
    · exact (D.line _).2.2.2.2.2.1 (x.trans h.symm)
    · exact (D.left D.short (by decide) (Nat.sub_add_cancel l)).2.2 (v.trans h.symm)
    · exact (D.four D.fu (Nat.sub_add_cancel l)).1 (v.trans h.symm)
    exact (D.four D.fv (Nat.sub_add_cancel l)).1 (v.trans h.symm)
  rintro ⟨low,no⟩
  by_cases h : Z g i=4
  · exact h
  have t := D.line i
  obtain ⟨j,c,s,ss,lv,e,z⟩ := D.reach (i:=i) (r:=10) (by decide) (show 3≤4 by decide)
    (show 4<Z g i by omega)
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

theorem highW (i) : W g i=4 ↔ W g i≠3 ∧ ¬(Z g i=4 ∨ seen (fun k => Y g k=4) i r ∨
    seen (fun k => Y g k=4) i b) := by
  unfold seen
  constructor
  · intro h
    refine ⟨by omega,?_⟩
    rintro (x|⟨l,v⟩|⟨l,v⟩)
    · exact (D.line _).2.2.2.2.2.2 (x.trans h.symm)
    · exact (D.four D.fu (Nat.sub_add_cancel l)).2 (v.trans h.symm)
    exact (D.four D.fv (Nat.sub_add_cancel l)).2 (v.trans h.symm)
  rintro ⟨low,no⟩
  by_cases h : W g i=4
  · exact h
  have t := D.line i
  obtain ⟨j,c,s,ss,lv,e,z⟩ := D.reach (i:=i) (r:=12) (by decide) (show 3≤4 by decide)
    (show 4<W g i by omega)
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

theorem noFit (ok : Fit a r b) : r<a := by
  have pa := D.ha.1;have pr := D.hr;have rb := D.rb
  obtain ⟨n,ln,modn,cp⟩ := D.copy
  apply Nat.lt_of_not_ge
  intro le
  · have t := (D.vals (n+a) (.inr ok)).1
    have h : X g (n+a)=3 := by
      apply t.mpr
      unfold x
      rw [←Nat.mod_add_mod,modn,Nat.zero_add,Nat.mod_eq_of_lt (show a<a+r+1 by omega)]
      split <;> try split
      all_goals omega
    unfold X at h;rw [cp] at h
    have z : Z g 0=3 := D.origin 0 pr
    exact (D.nine D.ha (i:=0) (j:=a) (by omega)).1 (z.trans h.symm)
end TwoFour
end ZSix
