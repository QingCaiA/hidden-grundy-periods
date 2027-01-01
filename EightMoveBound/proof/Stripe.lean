import PhasePair
import Schedule6
namespace ZSix
open PureGame PureGame.Rigidity Delay Seven Oct
set_option maxHeartbeats 2200000
variable {S : Nat → Prop} {g : Nat → Nat} {a b r v i j d : Nat}

variable {c : Nat}
namespace Stripe

def x (a r i : Nat) := i%(2*(a+r))<a ∨ 2*a+r≤i%(2*(a+r))
def y (a r i : Nat) := a+r≤i%(2*(a+r)) ∧ i%(2*(a+r))<2*a+r
def z (a r i : Nat) := i%(2*(a+r))<a+r
def w (a r i : Nat) := a+2*r≤i%(2*(a+r))

theorem move {L : Nat} (pl : 0<L) (cl : c<L) (eq : (b+c)%L=0) (i) :
    i<b ∨ (i-b)%L=i%L+c ∨ (i-b)%L+L=i%L+c := by
  by_cases h : i<b
  · exact .inl h
  have e : (i-b)%L=(i%L+c)%L := by
    rw [Nat.mod_add_mod,show i+c=(i-b)+(b+c) by omega,Nat.add_mod _ (b+c),eq,
        Nat.add_zero,Nat.mod_mod]
  have := Nat.mod_lt i pl
  by_cases s : i%L+c<L
  · rw [Nat.mod_eq_of_lt s] at e;omega
  rw [Nat.mod_eq_sub_mod (show L≤i%L+c by omega),Nat.mod_eq_of_lt (show i%L+c-L<L by omega)] at e
  omega

theorem model (pr : 0<r) (ra : r≤a) (cr : c<r) (eq : (b+c)%(2*(a+r))=0) (i) :
    (x a r i ↔ ¬((a≤i ∧ z a r (i-a)) ∨ (b≤i ∧ y a r (i-b)))) ∧
    (y a r i ↔ ¬(x a r i ∨ (a≤i ∧ w a r (i-a)) ∨ (r≤i ∧ x a r (i-r)) ∨
      (b≤i ∧ z a r (i-b)))) ∧
    (z a r i ↔ ¬(y a r i ∨ (r≤i ∧ y a r (i-r)) ∨ (b≤i ∧ w a r (i-b)))) ∧
    (w a r i ↔ ¬(z a r i ∨ (r≤i ∧ z a r (i-r)))) := by
  have pa := Schedule.step (show a<2*(a+r) by omega) i
  have u := Schedule.step (show r<2*(a+r) by omega) i
  have v := move (by omega) (by omega) eq i
  have l := Nat.mod_lt i (show 0<2*(a+r) by omega)
  have li := Nat.mod_le i (2*(a+r))
  have la := Nat.mod_lt (i-a) (show 0<2*(a+r) by omega)
  have lr := Nat.mod_lt (i-r) (show 0<2*(a+r) by omega)
  have lb := Nat.mod_lt (i-b) (show 0<2*(a+r) by omega)
  unfold x y z w
  refine ⟨?_,?_,?_,?_⟩ <;> omega
end Stripe

namespace PlusTwo
open Stripe
variable (D : PlusTwo S g a r b (13*b-2))
include D

theorem yZero (i) : Y g i=3 ↔ ¬(X g i=3 ∨ (a≤i ∧ W g (i-a)=3) ∨
    (r≤i ∧ X g (i-r)=3) ∨ (b≤i ∧ Z g (i-b)=3)) := by
  have ab := D.hb
  constructor
  · rintro e (h|⟨l,h⟩|⟨l,h⟩|⟨l,h⟩)
    · exact (D.line i).2.2.2.2.1 (h.trans e.symm)
    · exact (D.nine D.ha (Nat.sub_add_cancel l)).2 (h.trans e.symm)
    · exact (D.right D.su (Nat.sub_add_cancel l)).1 (h.trans e.symm)
    exact (D.left D.sv (by omega) (Nat.sub_add_cancel l)).2.1 (h.trans e.symm)
  intro h
  by_cases q : Y g i=3
  · exact q
  have := D.line i
  have := D.getY (i:=i) (Nat.le_refl 3) (by omega)
  omega

theorem xZero (i) : X g i=3 ↔ ¬((a≤i ∧ Z g (i-a)=3) ∨ (b≤i ∧ Y g (i-b)=3)) := by
  have ab := D.hb
  constructor
  · rintro e (⟨l,h⟩|⟨l,h⟩)
    · exact (D.nine D.ha (Nat.sub_add_cancel l)).1 (h.trans e.symm)
    exact (D.left D.sv (by omega) (Nat.sub_add_cancel l)).1 (h.trans e.symm)
  intro h
  by_cases q : X g i=3
  · exact q
  have := D.line i
  have := D.getX (i:=i) (Nat.le_refl 3) (by omega)
  omega

theorem zZero (i) : Z g i=3 ↔ ¬(Y g i=3 ∨ (r≤i ∧ Y g (i-r)=3) ∨
    (b≤i ∧ W g (i-b)=3)) := by
  have ab := D.hb
  constructor
  · rintro e (h|⟨l,h⟩|⟨l,h⟩)
    · exact (D.line i).2.2.2.2.2.1 (h.trans e.symm)
    · exact (D.right D.su (Nat.sub_add_cancel l)).2.1 (h.trans e.symm)
    exact (D.left D.sv (by omega) (Nat.sub_add_cancel l)).2.2 (h.trans e.symm)
  intro h
  by_cases q : Z g i=3
  · exact q
  have := D.line i
  have := D.getZ (i:=i) (Nat.le_refl 3) (by omega)
  omega

theorem wZero (i) : W g i=3 ↔ ¬(Z g i=3 ∨ (r≤i ∧ Z g (i-r)=3)) := by
  constructor
  · rintro e (h|⟨l,h⟩)
    · exact (D.line i).2.2.2.2.2.2 (h.trans e.symm)
    exact (D.right D.su (Nat.sub_add_cancel l)).2.2 (h.trans e.symm)
  intro h
  by_cases q : W g i=3
  · exact q
  have := D.line i
  have := D.getW (i:=i) (Nat.le_refl 3) (by omega)
  omega

theorem stripe (ra : r≤a) (cr : c<r) (eq : (b+c)%(2*(a+r))=0) (i) :
    (X g i=3 ↔ x a r i) ∧ (Y g i=3 ↔ y a r i) ∧
    (Z g i=3 ↔ z a r i) ∧ (W g i=3 ↔ w a r i) := by
  have pr := D.hr;have ab := D.hb
  induction i using Nat.strongRecOn with
  | ind i ih =>
    have reduce (d) (p : 0<d) :
        ((d≤i ∧ X g (i-d)=3) ↔ d≤i ∧ x a r (i-d)) ∧
        ((d≤i ∧ Y g (i-d)=3) ↔ d≤i ∧ y a r (i-d)) ∧
        ((d≤i ∧ Z g (i-d)=3) ↔ d≤i ∧ z a r (i-d)) ∧
        ((d≤i ∧ W g (i-d)=3) ↔ d≤i ∧ w a r (i-d)) := by
      by_cases e : d≤i
      · obtain ⟨k,l,m,n⟩ := ih (i-d) (by omega)
        simp [k,l,m,n]
      simp [e]
    obtain ⟨l,m,n,o⟩ := model pr ra cr eq i
    have s := reduce a D.ha.1
    have u := reduce r pr
    have v := reduce b (by omega)
    have xx : X g i=3 ↔ x a r i := by rw [D.xZero,s.2.2.1,v.2.1];exact l.symm
    have yy : Y g i=3 ↔ y a r i := by rw [D.yZero,xx,s.2.2.2,u.1,v.2.2.1];exact m.symm
    have zz : Z g i=3 ↔ z a r i := by rw [D.zZero,yy,u.2.1,v.2.2.2];exact n.symm
    refine ⟨xx,yy,zz,?_⟩
    rw [D.wZero,zz,u.2.2.1];exact o.symm
end PlusTwo
end ZSix
