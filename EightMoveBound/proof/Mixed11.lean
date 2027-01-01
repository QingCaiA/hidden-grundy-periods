import SixCore
namespace ZSix
open PureGame PureGame.Rigidity Delay Seven Oct
set_option maxHeartbeats 1900000
variable {S : Nat → Prop} {g : Nat → Nat} {a b r v i j : Nat}
structure Mixed11 (S : Nat → Prop) (g : Nat → Nat) (a r b : Nat) : Prop extends Field S g where
  ha : Nine S a
  hr : 0<r
  hb : 0<b
  ps : Pieces S eleven a (13*r+4) (13*b+2)

namespace Mixed11
variable (D : Mixed11 S g a r b)
include D

theorem su : S (13*r+4) := (D.ps _).mpr (.inr (.inr (.inl rfl)))
theorem sv : S (13*b+2) := (D.ps _).mpr (.inr (.inr (.inr rfl)))

theorem getX {i k} (hk : 3≤k) (h : k<X g i) :
    (a≤i ∧ Z g (i-a)=k) ∨
      (1≤i ∧ Y g (i-1)=k) := by
  obtain ⟨j,c,s,ss,lv,e,z⟩ := D.reach (i:=i) (r:=6) (by decide) hk h
  have u := (D.ps s).mp ss
  simp [eleven] at u
  have := D.ha.1;have := D.hr;have := D.hb
  unfold Live at lv
  have opt : (a≤i ∧ 13*j+c=13*(i-a)+10) ∨
      (1≤i ∧ 13*j+c=13*(i-1)+8) := by omega
  rcases opt with ⟨m,l⟩|⟨m,l⟩ <;> rw [l] at z
  · exact (.inl ⟨m,z⟩)
  exact (.inr ⟨m,z⟩)

theorem getY {i k} (hk : 3≤k) (h : k<Y g i) :
    X g i=k ∨
      (a≤i ∧ W g (i-a)=k) ∨
      (1≤i ∧ Z g (i-1)=k) ∨
      (b≤i ∧ X g (i-b)=k) := by
  obtain ⟨j,c,s,ss,lv,e,z⟩ := D.reach (i:=i) (r:=8) (by decide) hk h
  have u := (D.ps s).mp ss
  simp [eleven] at u
  have := D.ha.1;have := D.hr;have := D.hb
  unfold Live at lv
  have opt : (13*j+c=13*i+6) ∨
      (a≤i ∧ 13*j+c=13*(i-a)+12) ∨
      (1≤i ∧ 13*j+c=13*(i-1)+10) ∨
      (b≤i ∧ 13*j+c=13*(i-b)+6) := by omega
  rcases opt with l|⟨m,l⟩|⟨m,l⟩|⟨m,l⟩ <;> rw [l] at z
  · exact (.inl z)
  · exact (.inr (.inl ⟨m,z⟩))
  · exact (.inr (.inr (.inl ⟨m,z⟩)))
  exact (.inr (.inr (.inr ⟨m,z⟩)))

theorem getZ {i k} (hk : 3≤k) (h : k<Z g i) :
    Y g i=k ∨
      (1≤i ∧ W g (i-1)=k) ∨
      (r≤i ∧ X g (i-r)=k) ∨
      (b≤i ∧ Y g (i-b)=k) := by
  obtain ⟨j,c,s,ss,lv,e,z⟩ := D.reach (i:=i) (r:=10) (by decide) hk h
  have u := (D.ps s).mp ss
  simp [eleven] at u
  have := D.ha.1;have := D.hr;have := D.hb
  unfold Live at lv
  have opt : (13*j+c=13*i+8) ∨
      (1≤i ∧ 13*j+c=13*(i-1)+12) ∨
      (r≤i ∧ 13*j+c=13*(i-r)+6) ∨
      (b≤i ∧ 13*j+c=13*(i-b)+8) := by omega
  rcases opt with l|⟨m,l⟩|⟨m,l⟩|⟨m,l⟩ <;> rw [l] at z
  · exact (.inl z)
  · exact (.inr (.inl ⟨m,z⟩))
  · exact (.inr (.inr (.inl ⟨m,z⟩)))
  exact (.inr (.inr (.inr ⟨m,z⟩)))

theorem getW {i k} (hk : 3≤k) (h : k<W g i) :
    Z g i=k ∨
      (r≤i ∧ Y g (i-r)=k) ∨
      (b≤i ∧ Z g (i-b)=k) := by
  obtain ⟨j,c,s,ss,lv,e,z⟩ := D.reach (i:=i) (r:=12) (by decide) hk h
  have u := (D.ps s).mp ss
  simp [eleven] at u
  have := D.ha.1;have := D.hr;have := D.hb
  unfold Live at lv
  have opt : (13*j+c=13*i+10) ∨
      (r≤i ∧ 13*j+c=13*(i-r)+8) ∨
      (b≤i ∧ 13*j+c=13*(i-b)+10) := by omega
  rcases opt with l|⟨m,l⟩|⟨m,l⟩ <;> rw [l] at z
  · exact (.inl z)
  · exact (.inr (.inl ⟨m,z⟩))
  exact (.inr (.inr ⟨m,z⟩))
end Mixed11
end ZSix
