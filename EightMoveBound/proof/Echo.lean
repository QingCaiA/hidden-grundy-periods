import LongCases
import Insert
namespace Dly
open PureGame Delay Seven ZSix Zones
set_option maxHeartbeats 2400000
noncomputable section
variable {S : Nat → Prop} {g : Nat → Nat} {a r b : Nat}

def echo (s : Tape) (d : Cut) :=
  s.all fun c => s.all fun f =>
    (c.digit == f.digit || below c.hi one || below (plus d one) c.lo ||
      below f.hi (plus one d) || below (plus (plus d one) d) f.lo ||
      separate c f d)

theorem echoOK {s : Tape} {u v i k j} {d : Cut} (test : echo s d=true)
    (hi : 1≤i) (lt : i≤ev u v d) (p : Has u v s i k) (q : Has u v s (i+ev u v d) j) :
    k=j := by
  obtain ⟨c,m,l,h,rfl⟩ := p
  obtain ⟨f,n,e,w,rfl⟩ := q
  have ok := List.all_eq_true.mp (List.all_eq_true.mp test c m) f n
  simp only [separate,Bool.or_eq_true,beq_iff_eq] at ok
  have a : ev u v one=1 := by simp [ev,one]
  rcases ok with ((((eq|x)|x)|x)|x)|(x|x)
  · exact eq
  all_goals
    have y := le (u:=u) (v:=v) x
    try simp only [add] at y
    omega

def jump : Cut := ⟨6,2,1⟩

theorem repeatCheck : echo doubleBlock.x jump=true ∧ echo doubleBlock.y jump=true ∧
    echo doubleBlock.z jump=true ∧ echo doubleBlock.w jump=true := by decide +kernel

theorem seed (D : Game S g a r b) (hr : 2≤r) (ra : r<a) (e : b=2*(a+r+1)+1) :
    Flat g 13 (13*(a+r+1)) (13*b+2) := by
  let u := r-2
  let v := a-r-1
  let n := a+r+b+1
  let J := a+r+1
  have M := model u v doubleBlockOK
  have ea : ev u v doubleBlock.a=a := by simp only [doubleBlock,ev];unfold u v;omega
  have er : ev u v doubleBlock.r=r := by simp only [doubleBlock,ev];unfold u v;omega
  have eb : ev u v doubleBlock.b=b := by simp only [doubleBlock,ev];unfold u v;omega
  have eq : ev u v doubleBlock.q=n := by simp only [doubleBlock,ev];unfold u v n;omega
  have ej : ev u v jump=J := by simp only [jump,ev];unfold u v J;omega
  rw [ea,er,eb,eq] at M
  intro j l h
  let i := j/13
  have h1 : 1≤i := by unfold i;omega
  have lim : i≤J+1 := by unfold i J;omega
  have bound : i+J<n := by unfold J n at *;omega
  have hi : g (13*(i+J)+j%13)=g (13*i+j%13) := by
    by_cases cut : i≤J
    · have oneCol (f : Nat → Nat) (s : Tape) (ok : echo s jump=true) {T}
          (law : Law n (Has u v s) T)
          (m : mark f i=twice n (Has u v s) i)
          (p : mark f (i+J)=twice n (Has u v s) (i+J)) :
          f (i+J)=f i := by
        apply Eq.symm
        have q : i≤ev u v jump := by rwa [ej]
        apply echoOK ok h1 q
        · have z : mark f i (f i) := rfl
          rw [m] at z
          exact z.resolve_right (by rintro ⟨k,_⟩;omega)
        · rw [ej]
          have z : mark f (i+J) (f (i+J)) := rfl
          rw [p] at z
          exact z.resolve_right (by rintro ⟨k,_⟩;omega)
      obtain ⟨mx,my,mz,mw⟩ := realize D M i (by omega)
      obtain ⟨px,py,pz,pw⟩ := realize D M (i+J) (by omega)
      obtain ⟨cx,cy,cz,cw⟩ := repeatCheck
      exact fromRows D J ⟨oneCol _ _ cx M.X mx px,oneCol _ _ cy M.Y my py,
        oneCol _ _ cz M.Z mz pz,oneCol _ _ cw M.W mw pw⟩ _ (by omega)
    have low : j%13≤1 := by unfold i J at *;omega
    have f (k) : g (13*k+j%13)=PureGame.Rigidity.get PureGame.Rigidity.block7 (j%13) := by
      rw [D.info.2.2 _ (by unfold Live;omega),show (13*k+j%13)%13=j%13 by omega]
    rw [f,f]
  rw [show 13*(i+J)+j%13=j+13*(a+r+1) by unfold i J;omega,
    show 13*i+j%13=j by unfold i;omega] at hi
  exact hi
end
end Dly
