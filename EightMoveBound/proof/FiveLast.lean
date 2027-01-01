import FiveBounds
noncomputable section
namespace FifthMask
open PureGame Delay Seven ZSix
set_option maxHeartbeats 2200000
variable {S : Nat → Prop} {g : Nat → Nat} {a r b p M : Nat}

theorem shortSpec (D : Mixed11 S g a r b) (pu : Pure g (13*(b+1))) :
    Spec g (13*(b+1)) 0 := by
  have := D.hr
  exact exactOf D pu (by omega) (by omega)

theorem longSpec (D : Mixed11 S g a r b) (ne : b+1≠a+r)
    (pu : Pure g (13*(a+r+b+1))) : Spec g (13*(a+r+b+1)) 0 :=
  exactOf D pu (by omega) (.inr ne)

/-- Preserve the original restrictions on the same three parameters. -/
def Left (S : Nat → Prop) (g : Nat → Nat) : Prop :=
  ∃ a r b, Mixed11 S g a r b ∧ b+1≠a+r ∧
    (2≤a → 2≤r → 2≤b → a+r≤b ∨ 2*r≤b) ∧
    (∀ d, 1≤d → d<r → d<b → ¬(Y g (b-d)=4 ∧ Z g (b-d-1)=3)) ∧
    (r<a → b%(a+r+1)≠a+r-1 ∧ (2≤r → b%(a+r+1)≤1 ∨ 2*r≤b%(a+r+1))) ∧
    (∀ d, 0<d → d≤r → d+a≤b → ¬(Z g (b-d-1)=3 ∧ W g (b-d-a)=3)) ∧
    (r<a → a+r+1≤b → b%(a+r+1)≤1 ∨ 2*r+1≤b%(a+r+1)) ∧
    ¬Tail g (13*(b+1)) ∧ ¬Tail g (13*(a+r+b+1))

theorem cut (h : FiveLeft S g) (ub : ∀ s, S s → s≤M) (lt : 3*M<p) (l : Least g p) :
    Left S g := by
  obtain ⟨a,r,b,D,ne,e,u,v⟩ := h
  have pa := D.ha.1;have pr := D.hr;have pb := D.hb
  have ua := ub _ D.ha.2.1;have ur := ub _ D.su;have uv := ub _ D.sv
  have size : 13*(a+r+b+1)≤3*M := by
    by_cases f : 2≤a ∧ 2≤r ∧ 2≤b
    · have := e f.1 f.2.1 f.2.2;omega
    omega
  refine ⟨a,r,b,D,ne,e,u,v,fun _ => block D,fun ra h => gap D ra h (v ra).1,?_,?_⟩
  · intro t;have := l.2 _ t;omega
  intro t;have := l.2 _ t;omega

theorem main (W : Nat → Prop) (c : Nat) : Delay.Hides W 8 c ↔
    W=PureExp.profile ∧ 0<c ∧ Pure W 13 ∧ Least W 13 ∧ Trials W c Left := by
  rw [Residual.onlyFive]
  refine and_congr_right (fun _ => and_congr_right (fun _ => and_congr_right (fun _ =>
    and_congr_right (fun _ => ?_))))
  constructor
  · intro h N
    obtain ⟨L,g,M,p,lo,m,nd,len,t,s,z,e,l,x,rem,k,no,j⟩ := h N
    exact ⟨L,g,M,p,lo,m,nd,len,t,s,z,e,l,x,rem,k,no,cut j (fun i b => (t i b).2) k l⟩
  intro h N
  obtain ⟨L,g,M,p,lo,m,nd,len,t,s,z,e,l,x,rem,k,no,a,r,b,D,ne,w,u,v,_⟩ := h N
  exact ⟨L,g,M,p,lo,m,nd,len,t,s,z,e,l,x,rem,k,no,a,r,b,D,ne,w,u,v⟩
end FifthMask
