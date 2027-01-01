import SpectrumV
import Depth
namespace Dly
open PureGame PureGame.Rigidity Delay Seven ZSix
set_option maxHeartbeats 2400000
variable {S : Nat → Prop} {g : Nat → Nat} {a r b i j k m d n t h : Nat}

/-- Same residual conditions as FifthMask.Left, with new tests on the very same parameters. -/
def East (S : Nat → Prop) (g : Nat → Nat) : Prop :=
  ∃ a r b, Mixed11 S g a r b ∧ b+1≠a+r ∧
    (2≤a → 2≤r → 2≤b → a+r≤b ∨ 2*r≤b) ∧
    (∀ d, 1≤d → d<r → d<b → ¬(Y g (b-d)=4 ∧ Z g (b-d-1)=3)) ∧
    (r<a → b%(a+r+1)≠a+r-1 ∧ (2≤r → b%(a+r+1)≤1 ∨ 2*r≤b%(a+r+1))) ∧
    (∀ d, 0<d → d≤r → d+a≤b → ¬(Z g (b-d-1)=3 ∧ W g (b-d-a)=3)) ∧
    (r<a → a+r+1≤b → b%(a+r+1)≤1 ∨ 2*r+1≤b%(a+r+1)) ∧
    ¬Tail g (13*(b+1)) ∧ ¬Tail g (13*(a+r+b+1)) ∧
    2≤a ∧ a≤r ∧ a+r+1≤b ∧ b%(a+r+1)≠r ∧
    (a<r → b≠2*r+2 ∧ (3≤a → b≠2*r+3))

theorem restrict : FifthMask.Left S g ↔ East S g := by
  constructor
  · rintro ⟨a,r,b,D,h,w,u,v,f,c,p,q⟩
    exact ⟨a,r,b,D,h,w,u,v,f,c,p,q,eastRegion D p q⟩
  rintro ⟨a,r,b,D,h,w,u,v,f,c,p,q,_⟩
  exact ⟨a,r,b,D,h,w,u,v,f,c,p,q⟩

theorem size (D : Game S g a r b) (big : a+r+1≤b) (M : Nat)
    (m : S M) (ub : ∀ t, S t → t≤M) :
    M=13*b+2 ∧ Window.depth a r b=b ∧ 13*(a+r+b+1)≤2*M := by
  have := D.pa;have := ub _ D.sv;have e := (D.tab _).mp m
  simp [eleven] at e;unfold Window.depth;omega

theorem main (W : Nat → Prop) (c : Nat) : Delay.Hides W 8 c ↔
    W=PureExp.profile ∧ 0<c ∧ Pure W 13 ∧ Least W 13 ∧ Trials W c East := by
  have eq : FifthMask.Left=East := by funext S g;exact propext restrict
  rw [FifthMask.main,eq]

theorem residualDepth (D : Game S g a r b) {p : Nat} (pure0 : Pure g p)
    (big : a+r+1≤b) (pos : 0<k) :
    Pure g (13*k) ↔
    ((∀ i, i<b → X g (k+i)=X g i ∧ Y g (k+i)=Y g i ∧ Z g (k+i)=Z g i) ∧
     (∀ i, i<b → b≤i+a → W g (k+i)=W g i)) := by
  rw [←Window.checkPure D pure0 pos]
  have := D.pa
  have u : max r b=b := by omega
  have v : max a b=b := by omega
  simp only [Window.Test,Window.depth,u,v]
  constructor
  · rintro ⟨f,z,w⟩
    exact ⟨fun i l => ⟨(f i l (by omega)).1,(f i l (by omega)).2,z i l (by omega)⟩,w⟩
  rintro ⟨t,w⟩
  exact ⟨fun i l _ => ⟨(t i l).1,(t i l).2.1⟩,fun i l _ => (t i l).2.2,w⟩
end Dly
