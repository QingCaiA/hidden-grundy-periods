import VHigh
namespace Dly
open PureGame PureGame.Rigidity Delay Seven ZSix
set_option maxHeartbeats 2400000
variable {S : Nat → Prop} {g : Nat → Nat} {a r b i j k m d n t h : Nat}

theorem squareStop (D : Mixed11 S g a a b) (pa : 2≤a) (big : a+a+1<b)
    (p : Pure g (13*(a+a+b+1))) : False := by
  let J := a+a+1
  change J<b at big
  have G := gameOf D
  have start : Z g a=5 := by
    have x : X g a=5 := by
      have z := (D.head D.hr).2.1
      have y : Y g (a-1)=4 := (before D.toBoard D.ha (by omega)).2.1
      have m := G.mexX a
      simp only [Mex,Zones.join,Zones.lag,mark,Nat.sub_self] at m
      have := m.2.2 5 (by decide)
      omega
    have y := (D.line a).2.2.2.2.1
    have w := (D.head (i:=a-1) (by omega)).2.2
    have t : X g 0=3 := (before D.toBoard D.ha (by omega)).1
    have m := G.mexZ a
    simp only [Mex,Zones.join,Zones.lag,mark,Nat.sub_self] at m
    have := m.2.2 5 (by decide)
    unfold J at *;omega
  have w := loaded D pa (Nat.le_refl a) J big (by unfold J;rw [Nat.mod_self,Nat.sub_self])
  have pre := eastPre D pa (Nat.le_refl a)
  have z0 := (pre J big).2.2.1
  rw [show J%(a+a+1)=0 by exact Nat.mod_self _] at z0
  have no : Z g J≠3 := by unfold J at *;omega
  have run (i) (l : J≤i) (hi : i≤J+a) :
      X g i=3 ∧ Y g i≠3 ∧ (J<i → i<J+a → Z g i=3) := by
    induction i using Nat.strongRecOn with
    | ind i ih =>
      have x : X g i=3 := by
        by_cases e : i=J
        · subst i;exact (pre J big).1.mpr (.inr ⟨Nat.le_refl _,by change J%J≤a;rw [Nat.mod_self];omega⟩)
        have y := (ih (i-1) (by omega) (by omega) (by omega)).2.1
        by_cases f : i=J+a
        · rw [G.bitX3,f,Nat.add_sub_cancel];subst i;omega
        have v := (pre (i-a) (by omega)).2.2.1
        rw [Nat.mod_eq_of_lt (by unfold J at *;omega : i-a<a+a+1)] at v
        rw [G.bitX3];unfold J at *;omega
      have y : Y g i≠3 := fun e => (D.line i).2.2.2.2.1 (x.trans e.symm)
      refine ⟨x,y,fun lo h => ?_⟩
      have v := (pre (i-a) (by omega)).1
      have w' : W g (i-1)≠3 := by
        by_cases e : i-1=J
        · rw [e];omega
        have t := (ih (i-1) (by omega) (by omega) (by omega)).2.2 (by omega) (by omega)
        exact fun u => (D.line _).2.2.2.2.2.2 (t.trans u.symm)
      have yy : Y g (i-b)=4 := (before D.toBoard D.ha (by omega)).2.1
      rw [G.bitZ3];unfold J at *;omega
  have x := (run (J+a) (by omega) (by omega)).1
  have z := (run (J+a-1) (by omega) (by omega)).2.2 (by omega) (by omega)
  have v : X g (J+a-b)=3 := (before D.toBoard D.ha (by omega)).1
  have y : Y g (J+a)=5 := by
    have m := G.mexY (J+a)
    simp only [Mex,Zones.join,Zones.lag,mark,Nat.add_sub_cancel] at m
    have := m.2.2 5 (by decide)
    omega
  exact crossB D p a (y.trans start.symm)
end Dly
