import EastOne
import EastPrefix
namespace Dly
open PureGame PureGame.Rigidity Delay Seven ZSix
set_option maxHeartbeats 2400000
variable {S : Nat → Prop} {g : Nat → Nat} {a r b i j k m d n t h : Nat}

theorem eastDeath (D : Mixed11 S g a r b) (pa : 2≤a) (ar : a≤r) (big : a+r≤b)
    (m : b%(a+r+1)=r) : False := by
  have G := gameOf D
  have pr := D.hr
  let J := a+r+1
  have bl : J≤b := by
    by_cases small : b<J
    · rw [Nat.mod_eq_of_lt small] at m;omega
    omega
  have loc : J≤b-r ∧ (b-r)%J=0 := by
    have u := Schedule.step (show r<J by unfold J;omega) b
    have t := Nat.mod_lt (b-r) (show 0<J by unfold J;omega)
    have v := Schedule.early (L:=J) (n:=b-r)
    unfold J at *;omega
  have front (i) (l : b≤i) (u : i<b+r) : X g (i-r)=3 := by
    apply (eastPre D pa ar _ (by omega : i-r<b)).1.mpr
    right
    have eq : (i-r)%J=i-b := by
      calc
        (i-r)%J = ((b-r)+(i-b))%J := by congr 1;omega
        _ = i-b := by rw [Nat.add_mod,loc.2,Nat.zero_add,Nat.mod_mod,
          Nat.mod_eq_of_lt (show i-b<J by unfold J;omega)]
    exact ⟨by change J≤i-r;omega,by change (i-r)%J≤r;omega⟩
  have stop (i) (l : b≤i) : Y g i≠3 ∧ Z g i≠3 := by
    induction i using Nat.strongRecOn with
    | ind i ih =>
      have h : Y g i≠3 := by
        by_cases v : i<b+a
        · have x : X g (i-b)=3 := (before D.toBoard D.ha (by omega)).1
          rw [Ne,G.bitY3];omega
        have z := (ih (i-a) (by omega) (by omega)).2
        have y := (ih (i-1) (by omega) (by omega)).1
        have x : X g i=3 := by rw [G.bitX3];omega
        exact fun k => (D.line _).2.2.2.2.1 (x.trans k.symm)
      refine ⟨h,?_⟩
      by_cases v : i<b+r
      · have := front i l v;rw [Ne,G.bitZ3];omega
      by_cases hi : b+r+a≤i
      · have z := (ih (i-r-a) (by omega) (by omega)).2
        have y := (ih (i-r-1) (by omega) (by omega)).1
        have x : X g (i-r)=3 := by rw [G.bitX3];omega
        rw [Ne,G.bitZ3];omega
      by_cases e : i=b+r
      · subst i
        have x : X g b=3 := by
          have q := (eastPre D pa ar (b-a) (by omega)).2.2.1
          have v := (eastPre D pa ar (b-1) (by omega)).2.1
          have h := Schedule.step (by omega : a<a+r+1) b
          have h' := Schedule.step (by omega : 1<a+r+1) b
          have := Nat.mod_lt (b-a) (show 0<a+r+1 by omega)
          have := Nat.mod_lt (b-1) (show 0<a+r+1 by omega)
          rw [G.bitX3];unfold J at *;omega
        rw [Ne,G.bitZ3,Nat.add_sub_cancel];omega
      have z := (ih (i-1) (by omega) (by omega)).2
      have y := (ih (i-1-r) (by omega) (by omega)).1
      have z' := (eastPre D pa ar (i-1-b) (by omega)).2.2.1
      rw [Nat.mod_eq_of_lt (by omega : i-1-b<a+r+1)] at z'
      have w : W g (i-1)=3 := by rw [G.bitW3];omega
      rw [Ne,G.bitZ3];omega
  obtain ⟨n,u,_,p⟩ := copy D 1 (by decide) b
  have z := (stop n (by omega)).2
  have t := (D.head pr).2.1
  unfold Z at z t
  rw [Nat.add_comm,p.2] at z
  simp only [Nat.mul_zero,Nat.zero_add] at t
  contradiction
end Dly
