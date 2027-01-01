import Queue
namespace Dly
open PureGame PureGame.Rigidity Delay Seven ZSix
set_option maxHeartbeats 2400000
variable {S : Nat → Prop} {g : Nat → Nat} {a r b i j k m d n t h : Nat}

open Zones
namespace Window
theorem diagonalRows (D : Game S g a a 1) (p : 2≤a) :
    (∀ i, i<a → X g i=3 ∧ Y g i=4 ∧ Z g i=3 ∧ W g i=4) ∧ X g a=5 := by
  let u := a-2
  have M := model u 0 diagonalOK
  have e1 : ev u 0 diagonal.a=a := by simp only [diagonal,ev];unfold u;omega
  have e2 : ev u 0 diagonal.r=a := by simp only [diagonal,ev];unfold u;omega
  have e3 : ev u 0 diagonal.b=1 := by simp [diagonal,ev]
  have e4 : ev u 0 diagonal.q=a+a+2 := by simp only [diagonal,ev];unfold u;omega
  rw [e1,e2,e3,e4] at M
  constructor
  · intro i h
    obtain ⟨x,y,z,w⟩ := realize D M i (by omega)
    change mark (X g) i 3 ∧ mark (Y g) i 4 ∧ mark (Z g) i 3 ∧ mark (W g) i 4
    rw [x,y,z,w]
    refine ⟨.inl ?_,.inl ?_,.inl ?_,.inl ?_⟩
    all_goals
      refine ⟨_,List.Mem.head _,?_,?_,rfl⟩ <;> simp [ev,u] <;> omega
  have x := (realize D M a (by omega)).1
  change mark (X g) a 5
  rw [x]
  exact .inl ⟨_,List.Mem.tail _ (List.Mem.head _),by simp [ev,u];omega,by simp [ev,u];omega,rfl⟩

def History (g : Nat → Nat) (i j w : Nat) :=
  w≤i ∧ w≤j ∧ ∀ d, 1≤d → d≤w → ∀ c, c<13 → g (13*(i-d)+c)=g (13*(j-d)+c)

/-- Compare two real row-boundary windows of the SAME ordinary pure game.
    s=1 proves sharp depth, s=2 is the actual short candidate when b=1. -/
theorem sharpDepth (D : Game S g a a 1) (pa : 2≤a) (hs : 1≤t) (ht : t≤a) :
    let q := 2*a+2
    ∃ i, q≤i ∧ History g i (i+t) (a-t) ∧ X g i=3 ∧ X g (i+t)=5 := by
  let q := 2*a+2
  have pu := (exactLong D (.inl ⟨pa,rfl,rfl⟩)).1
  rw [show a+a+1+1=q by unfold q;omega] at pu
  have rep (j c) : g (13*(q+j)+c)=g (13*j+c) := by
    rw [Nat.mul_add,Nat.add_assoc,Nat.add_comm,pu.2]
  obtain ⟨p,f⟩ := diagonalRows D pa
  refine ⟨q+(a-t),by unfold q;omega,⟨by omega,by omega,?_⟩,?_,?_⟩
  · intro d l u c b
    rw [show q+(a-t)-d=q+(a-t-d) by omega,show q+(a-t)+t-d=q+(a-t-d+t) by omega,
      rep,rep]
    apply Eq.symm
    apply fromRows D t _ c b
    obtain ⟨x,y,z,w⟩ := p (a-t-d) (by omega)
    obtain ⟨e,h,k,m⟩ := p (a-t-d+t) (by omega)
    exact ⟨e.trans x.symm,h.trans y.symm,k.trans z.symm,m.trans w.symm⟩
  · unfold X;rw [rep];exact (p (a-t) (by omega)).1
  unfold X;rw [show q+(a-t)+t=q+a by omega,rep];exact f
end Window
end Dly
