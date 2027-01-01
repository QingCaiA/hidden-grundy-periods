import VCut
namespace Dly
open PureGame PureGame.Rigidity Delay Seven ZSix
set_option maxHeartbeats 2400000
variable {S : Nat → Prop} {g : Nat → Nat} {a r b i j k m d n t h : Nat}

theorem crossB (D : Mixed11 S g a r b) (p : Pure g (13*(a+r+b+1))) (i : Nat) :
    Y g (a+r+1+i)≠Z g i := by
  have h := (D.right D.sv (i:=a+r+1+i) (j:=i+(a+r+b+1)) (by omega)).2.1
  unfold Z at h ⊢
  rwa [Nat.mul_add,Nat.add_right_comm _ (13*(a+r+b+1)) 10,p.2] at h

theorem xfour (D : Mixed11 S g a r b) (pa : 2≤a) (ar : a<r)
    (i) (l : a<i) (e : i≤a+2) (lt : i<b) : X g i=4 := by
  have G := gameOf D
  have z := (D.head (i:=i-a) (by omega)).2.1
  have u := (D.head (i:=i-1-a) (by omega)).2.2
  have y := (D.nine D.ha (i:=i-1-a) (j:=i-1) (by omega)).2
  have t := (eastPre D pa (by omega) i lt).1
  rw [G.bitX4];omega

theorem earlyFive (D : Mixed11 S g a r b) (pa : 2≤a) (ar : a<r)
    (lt : a+r+1+1<b) : Z g (a+r+1+1)=5 := by
  let J := a+r+1
  have G := gameOf D
  have x := xfour D pa ar (a+1) (by omega) (by omega) (by omega)
  have x' := xfour D pa ar (a+2) (by omega) (by omega) (by omega)
  have z : Z g J≠4 := fun h =>
    (D.four D.su (i:=a+1) (j:=J) (by unfold J;omega)).1 (x.trans h.symm)
  have w : W g J=3 := by
    have u := (eastPre D pa (by omega) J (by unfold J;omega)).2.2.2
    rw [show J%(a+r+1)=0 by exact Nat.mod_self _] at u;unfold J at *;omega
  have y : Y g (J+1)=4 := by
    have e := (eastPre D pa (by omega) (J+1) lt).1
    rw [show (J+1)%(a+r+1)=1 by
      unfold J;rw [Nat.add_mod,Nat.mod_self,Nat.zero_add,Nat.mod_mod,Nat.mod_eq_of_lt (by omega)]] at e
    have f := (eastPre D pa (by omega) (r+2) (by omega)).2.2.2
    rw [Nat.mod_eq_of_lt (by omega : r+2<a+r+1)] at f
    have n := (D.line (J+1)).2.2.2.2.1
    rw [G.bitY4,Nat.add_sub_cancel,show J+1-a=r+2 by unfold J;omega]
    unfold J at *;omega
  have u := G.mexZ (J+1)
  simp only [Mex,Zones.join,Zones.lag,mark,Nat.add_sub_cancel,
    show J+1-r=a+2 by unfold J;omega] at u
  have v := u.2.2 5 (by decide)
  have lo := u.1
  have hit := u.2.1
  change Z g (J+1)=5
  change J+1<b at lt
  omega

theorem lateFive (D : Mixed11 S g a r b) (pa : 2≤a) (ar : a<r)
    (lt : 2*(a+r+1)+1<b) : Y g (a+r+1+(a+r+1+1))=5 := by
  let J := a+r+1
  change 2*J+1<b at lt
  have G := gameOf D
  have bits (d) (p : d<J) := eastPre D pa (by omega) (J+d) (by omega)
  have xx (d) (p : d≤r) : X g (J+d)=3 := by
    apply (bits d (by unfold J;omega)).1.mpr
    right
    have m : (J+d)%J=d := by rw [Nat.add_mod,Nat.mod_self,Nat.zero_add,Nat.mod_mod,
      Nat.mod_eq_of_lt (by unfold J;omega)]
    exact ⟨by unfold J;omega,by rwa [m]⟩
  have ww (d) (l : r≤d) (p : d<J) : W g (J+d)=3 := by
    apply (bits d p).2.2.2.mpr
    left
    change r≤(J+d)%J
    rw [Nat.add_mod,Nat.mod_self,Nat.zero_add,Nat.mod_mod,Nat.mod_eq_of_lt p]
    exact l
  have zz (i) (l : 2*J-2≤i) (p : i≤2*J) (y : Y g i≠4) : Z g i=4 := by
    have w : W g (i-1)=3 := by
      rw [show i-1=J+(i-1-J) by unfold J at *;omega]
      exact ww _ (by unfold J at *;omega) (by omega)
    have x : X g (i-r)=3 := by
      rw [show i-r=J+(i-r-J) by unfold J at *;omega]
      exact xx _ (by unfold J at *;omega)
    rw [G.bitZ4,Ne,G.bitZ3];unfold J at *;omega
  have y0 : Y g (2*J-2)=3 := by
    apply (eastPre D pa (by omega) _ (by omega : 2*J-2<b)).2.1.mpr
    have eq : (2*J-2)%J=J-2 := by
      rw [Nat.mod_eq_sub_mod (by unfold J;omega),show 2*J-2-J=J-2 by omega,
        Nat.mod_eq_of_lt (by unfold J;omega)]
    unfold J at *;omega
  have z0 := zz (2*J-2) (by omega) (by omega) (by omega)
  have avoid (i) (l : 1≤i) (f : Z g (i-1)=4) : Y g i≠4 :=
    fun h => (D.left D.short (by decide) (Nat.sub_add_cancel l)).2.1 (f.trans h.symm)
  have z1 := zz (2*J-1) (by omega) (by omega)
    (avoid _ (by unfold J;omega) (by rwa [show 2*J-1-1=2*J-2 by omega]))
  have z2 := zz (2*J) (by omega) (by omega) (avoid _ (by unfold J;omega) z1)
  have w : W g (2*J+1-a)=3 := by
    rw [show 2*J+1-a=J+(r+2) by unfold J;omega]
    exact ww _ (by omega) (by unfold J;omega)
  have x : X g (2*J+1)=3 := by
    apply (eastPre D pa (by omega) _ lt).1.mpr
    have m : (2*J+1)%J=1 := by
      rw [Nat.add_mod,Nat.mul_mod_left,Nat.zero_add,Nat.mod_mod,Nat.mod_eq_of_lt (by unfold J;omega)]
    unfold J at *;omega
  have u := G.mexY (2*J+1)
  simp only [Mex,Zones.join,Zones.lag,mark,Nat.add_sub_cancel] at u
  have v := u.2.2 5 (by decide)
  have lo := u.1
  have hit := u.2.1
  rw [show a+r+1+(a+r+1+1)=2*J+1 by unfold J;omega]
  unfold J at *;omega

theorem cap (D : Mixed11 S g a r b) (pa : 2≤a) (ar : a<r)
    (p : Pure g (13*(a+r+b+1))) : b≤2*(a+r+1)+1 := by
  by_cases h : 2*(a+r+1)+1<b
  · exact False.elim (crossB D p _ ((lateFive D pa ar h).trans (earlyFive D pa ar (by omega)).symm))
  omega
end Dly
