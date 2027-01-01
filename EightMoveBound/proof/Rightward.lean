import SixCore
namespace ZSix
open PureGame PureGame.Rigidity Delay Seven Oct
set_option maxHeartbeats 1900000
variable {S : Nat → Prop} {g : Nat → Nat} {a b r v i j : Nat}
structure PlusTwo (S : Nat → Prop) (g : Nat → Nat) (a r b v : Nat) : Prop extends Field S g where
  ha : Nine S a
  hr : 0<r
  hb : a<b
  ps : Pieces S ten a (13*r+2) v
  tag : v=13*b-4 ∨ v=13*b-2
  lead : Lead a (13*r+2) v

namespace PlusTwo
variable (D : PlusTwo S g a r b v)
include D

theorem su : S (13*r+2) := (D.ps _).mpr (.inr (.inr (.inl rfl)))
theorem sv : S v := (D.ps _).mpr (.inr (.inr (.inr rfl)))

theorem getX {i k} (hk : 3≤k) (h : k<X g i) :
    (a≤i ∧ Z g (i-a)=k) ∨
      (v=13*b-4 ∧ b≤i ∧ Z g (i-b)=k) ∨
      (v=13*b-2 ∧ b≤i ∧ Y g (i-b)=k) := by
  obtain ⟨j,c,s,ss,lv,e,z⟩ := D.reach (i:=i) (r:=6) (by decide) hk h
  have u := (D.ps s).mp ss
  simp [ten] at u
  have := D.ha.1;have := D.hr;have := D.hb;have := D.tag
  unfold Live at lv
  have opt : (a≤i ∧ 13*j+c=13*(i-a)+10) ∨
      (v=13*b-4 ∧ b≤i ∧ 13*j+c=13*(i-b)+10) ∨
      (v=13*b-2 ∧ b≤i ∧ 13*j+c=13*(i-b)+8) := by omega
  rcases opt with ⟨m,l⟩|⟨p,m,l⟩|⟨p,m,l⟩ <;> rw [l] at z
  · exact (.inl ⟨m,z⟩)
  · exact (.inr (.inl ⟨p,m,z⟩))
  exact (.inr (.inr ⟨p,m,z⟩))

theorem getY {i k} (hk : 3≤k) (h : k<Y g i) :
    X g i=k ∨
      (a≤i ∧ W g (i-a)=k) ∨
      (r≤i ∧ X g (i-r)=k) ∨
      (v=13*b-4 ∧ b≤i ∧ W g (i-b)=k) ∨
      (v=13*b-2 ∧ b≤i ∧ Z g (i-b)=k) := by
  obtain ⟨j,c,s,ss,lv,e,z⟩ := D.reach (i:=i) (r:=8) (by decide) hk h
  have u := (D.ps s).mp ss
  simp [ten] at u
  have := D.ha.1;have := D.hr;have := D.hb;have := D.tag
  unfold Live at lv
  have opt : (13*j+c=13*i+6) ∨
      (a≤i ∧ 13*j+c=13*(i-a)+12) ∨
      (r≤i ∧ 13*j+c=13*(i-r)+6) ∨
      (v=13*b-4 ∧ b≤i ∧ 13*j+c=13*(i-b)+12) ∨
      (v=13*b-2 ∧ b≤i ∧ 13*j+c=13*(i-b)+10) := by omega
  rcases opt with l|⟨m,l⟩|⟨m,l⟩|⟨p,m,l⟩|⟨p,m,l⟩ <;> rw [l] at z
  · exact (.inl z)
  · exact (.inr (.inl ⟨m,z⟩))
  · exact (.inr (.inr (.inl ⟨m,z⟩)))
  · exact (.inr (.inr (.inr (.inl ⟨p,m,z⟩))))
  exact (.inr (.inr (.inr (.inr ⟨p,m,z⟩))))

theorem getZ {i k} (hk : 3≤k) (h : k<Z g i) :
    Y g i=k ∨
      (r≤i ∧ Y g (i-r)=k) ∨
      (v=13*b-2 ∧ b≤i ∧ W g (i-b)=k) := by
  obtain ⟨j,c,s,ss,lv,e,z⟩ := D.reach (i:=i) (r:=10) (by decide) hk h
  have u := (D.ps s).mp ss
  simp [ten] at u
  have := D.ha.1;have := D.hr;have := D.hb;have := D.tag
  unfold Live at lv
  have opt : (13*j+c=13*i+8) ∨
      (r≤i ∧ 13*j+c=13*(i-r)+8) ∨
      (v=13*b-2 ∧ b≤i ∧ 13*j+c=13*(i-b)+12) := by omega
  rcases opt with l|⟨m,l⟩|⟨p,m,l⟩ <;> rw [l] at z
  · exact (.inl z)
  · exact (.inr (.inl ⟨m,z⟩))
  exact (.inr (.inr ⟨p,m,z⟩))

theorem getW {i k} (hk : 3≤k) (h : k<W g i) :
    Z g i=k ∨
      (r≤i ∧ Z g (i-r)=k) := by
  obtain ⟨j,c,s,ss,lv,e,z⟩ := D.reach (i:=i) (r:=12) (by decide) hk h
  have u := (D.ps s).mp ss
  simp [ten] at u
  have := D.ha.1;have := D.hr;have := D.hb;have := D.tag
  unfold Live at lv
  have opt : (13*j+c=13*i+10) ∨
      (r≤i ∧ 13*j+c=13*(i-r)+10) := by omega
  rcases opt with l|⟨m,l⟩ <;> rw [l] at z
  · exact (.inl z)
  exact (.inr ⟨m,z⟩)
end PlusTwo
end ZSix
