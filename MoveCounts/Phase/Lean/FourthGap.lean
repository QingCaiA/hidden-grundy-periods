import FourthStart
namespace ZSix.Plus
open PureGame PureGame.Rigidity Delay Seven Oct
set_option maxHeartbeats 1600000
variable {S : Nat → Prop} {g : Nat → Nat} {a b r i j : Nat}
variable (D : Fourth S g a r b)
include D

theorem residualPhase (hi : i<b) (hx : X g i=3) (hz : Z g i≠3) :
    r≤i%(a+r) ∧ phase a (i%(a+r))=3 := by
  let k := i%(a+r)
  have pa := D.ha.1;have ab := D.hb
  have lt : k<a+r := Nat.mod_lt _ (by omega)
  have kle : k≤i := Nat.mod_le _ _
  have h : phase a k=3 := by
    by_cases l : k<a
    · exact start l
    have m := swap pa (k-a)
    rw [Nat.sub_add_cancel (show a≤k by omega)] at m
    have step := D.nine D.ha (i:=i-a) (j:=i) (by omega)
    have d : (i-a)%(a+r)=k-a := by
      have eq : i-a=k-a+(a+r)*(i/(a+r)) := by
        have e : k+(a+r)*(i/(a+r))=i := Nat.mod_add_div i (a+r)
        omega
      rw [eq,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega : k-a<a+r)]
    have ll := D.modZ (i:=i-a) (by omega)
    rw [d] at ll
    have := bits a (k-a);omega
  have z := (D.modZ hi).mpr
  exact ⟨Nat.le_of_not_gt fun u => hz (z ⟨u,h⟩),h⟩

theorem separate (hi : i<b) (hx : X g i=3) (hz : Z g i≠3)
    (e : b+j=i+a+r) : phase a j=3 := by
  have pa := D.ha.1;have ab := D.hb;have pr := D.hr
  let k := i%(a+r)
  let o := (a+r)*(i/(a+r))
  have off : k+o=i := Nat.mod_add_div _ _
  have lt : k<a+r := Nat.mod_lt _ (by omega)
  obtain ⟨lo,good⟩ : r≤k ∧ phase a k=3 := D.residualPhase hi hx hz
  have ban (x : Nat) (low : b≤x+a) (high : x<b)
      (xr : x%(a+r)<r) (ph : phase a (x%(a+r))=3) : False :=
    D.gap high low ((D.modZ high).mpr ⟨xr,ph⟩)
  by_cases h : phase a j=3
  · exact h
  have ja : a≤j := Nat.le_of_not_lt fun l => h (start l)
  by_cases l : j≤k
  · obtain ⟨u,us,ul,up⟩ := contrast pa l (by omega)
    have m : (u+o+(a+r))%(a+r)=u := by
      unfold o
      rw [Nat.add_mod_right,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega : u<a+r)]
    exact False.elim (ban (u+o+(a+r)) (by omega) (by omega) (by rw [m];omega) (by rw [m];exact up))
  have z := betweenBits pa (x:=r-1) (y:=k) (z:=j) (by omega) (by omega) (by omega) (by omega)
  have m : (r-1+o)%(a+r)=r-1 := by
    unfold o
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega : r-1<a+r)]
  exact False.elim (ban (r-1+o) (by omega) (by omega) (by rw [m];omega) (by rw [m,z,good]))
end ZSix.Plus
