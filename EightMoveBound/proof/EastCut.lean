import Wavelet
namespace Cls
namespace Bands
open PureGame Delay Seven ZSix Dly
set_option maxHeartbeats 900000
variable {S : Nat → Prop} {g : Nat → Nat} {a r b m s v q : Nat}

def Chain (g : Nat → Nat) (a r b m s : Nat) :=
  ∀ q, (a+r+1) ∣ q → q+m≤b →
    ∃ d, Piece g a r (s+q) (if q+m=b then m else 0) d ∧
         (q=0 → a+d+m≤r+1) ∧ (0<s+q → 0<d)

theorem gap (dv : a+r+1 ∣ b-m) (l : q+m<b) (ds : a+r+1 ∣ q) :
    q+(a+r+1)+m≤b := by
  have h : a+r+1 ∣ b-m-q := Nat.dvd_sub dv ds
  have := Nat.le_of_dvd (by omega) h
  omega

theorem extend (D : Game S g a r b) (pa : 2≤a) (er : a+m≤r)
    (big : a+r+1+m≤b) (dv : a+r+1 ∣ b-m)
    (earlier : s=0 ∨ ∃ v, s=v+(b+(a+r+1)) ∧ Chain g a r b m v) :
    Chain g a r b m s := by
  intro q
  induction q using Nat.strongRecOn with
  | ind q ih =>
    intro ds le
    let e := if q+m=b then m else 0
    have em : e≤m := by unfold e;split <;> omega
    have far : ∃ w, Far g a r b (s+q) e w := by
      by_cases eq : q+m=b
      · have eqm : e=m := ite_eq_left eq
        obtain ⟨d,pc,sz,_⟩ := ih 0 (by omega) (Nat.dvd_zero _) (by omega)
        rw [Nat.add_zero,ite_eq_right (by omega : ¬0+m=b)] at pc
        rw [eqm]
        refine ⟨m+d,incoming pa er (by omega : s+q+m=b+s) pc (sz rfl) ?_⟩
        intro j l
        rcases earlier with rfl|⟨v,sv,k⟩
        · omega
        obtain ⟨u,t,_,_⟩ := k (b-m) dv (by omega)
        rw [ite_eq_left (show b-m+m=b by omega)] at t
        obtain ⟨_,p,z⟩ := t
        have z0 := (z (a+r+1+j) (by omega)).2.2.1
        rw [show s+q+j-b=v+(b-m)+(a+r+1+j) by omega]
        omega
      have bound := gap dv (by omega : q+m<b) ds
      have ez : e=0 := ite_eq_right eq
      rw [ez]
      rcases earlier with rfl|⟨v,sv,k⟩
      · exact ⟨r,vacant (by omega)⟩
      obtain ⟨u,t,_,_⟩ := k (q+(a+r+1)) (Nat.dvd_add ds (Nat.dvd_refl _)) bound
      have z := t.1
      exact ⟨_,incoming pa (by omega) (by omega : s+q+0=b+(v+(q+(a+r+1)))) t
        (by omega) (fun _ h => by omega)⟩
    obtain ⟨w,F⟩ := far
    change ∃ d, Piece g a r (s+q) e d ∧ _ 
    by_cases zero : q=0
    · subst q
      have ez : e=0 := ite_eq_right (by omega)
      rcases earlier with rfl|⟨v,sv,k⟩
      · obtain ⟨d,t,_,u⟩ := forge D pa (f:=0) (h:=0) (by omega) (.inl ⟨rfl,ez,rfl,rfl⟩) F
        have dt : d=0 := by
          obtain ⟨_,p,z⟩ := t
          have bit := Dly.Game.bitZ3 D 0
          have xx := Dly.Game.bitX3 D 0
          have yy := Dly.Game.bitY3 D 0
          have z0 := (z 0 (by omega)).2.2.1
          have pr := D.pr;have pb := D.pb
          simp only [Nat.zero_add] at z0
          omega
        exact ⟨d,t,by omega,by omega⟩
      obtain ⟨u,t,_,_⟩ := k (b-m) dv (by omega)
      rw [ite_eq_left (show b-m+m=b by omega)] at t
      obtain ⟨d,z,l,h⟩ := forge D pa (f:=m) (h:=u) (by omega)
        (.inr ⟨v+(b-m),by omega,t⟩) F
      exact ⟨d,z,fun _ => l,fun k => Nat.lt_of_le_of_lt (Nat.zero_le _) (h k)⟩
    have jq := Nat.le_of_dvd (by omega) ds
    obtain ⟨u,t,_,_⟩ := ih (q-(a+r+1)) (by omega) (Nat.dvd_sub ds (Nat.dvd_refl _)) (by omega)
    rw [ite_eq_right (show ¬q-(a+r+1)+m=b by omega)] at t
    obtain ⟨d,z,_,h⟩ := forge D pa (f:=0) (h:=u) (by omega)
      (.inr ⟨s+(q-(a+r+1)),by omega,t⟩) F
    exact ⟨d,z,fun k => False.elim (zero k),fun k => Nat.lt_of_le_of_lt (Nat.zero_le _) (h k)⟩

theorem chains (D : Game S g a r b) (pa : 2≤a) (er : a+m≤r)
    (big : a+r+1+m≤b) (dv : a+r+1 ∣ b-m)
    (n : Nat) : Chain g a r b m ((b+(a+r+1))*n) := by
  induction n with
  | zero => exact extend D pa er big dv (.inl (Nat.mul_zero _))
  | succ n ih => exact extend D pa er big dv (.inr ⟨_,Nat.mul_succ _ _,ih⟩)

theorem missing (D : Game S g a r b) (pa : 2≤a) (ar : a≤r) (big : a+r+1≤b)
    (low : b%(a+r+1)≤r-a) (n : Nat) (pos : 0<n) :
    Z g ((b+(a+r+1))*n) ≠ 3 := by
  let m := b%(a+r+1)
  have em : a+m≤r := by unfold m;omega
  have dv : a+r+1 ∣ b-m := ⟨b/(a+r+1),by
    have := Nat.mod_add_div b (a+r+1); unfold m;omega⟩
  have bound := Nat.le_of_dvd (by omega) dv
  have c := chains D pa em (by omega) dv n
  obtain ⟨d,⟨_,u,z⟩,_,k⟩ := c 0 (Nat.dvd_zero _) (by omega)
  have p := Nat.mul_pos (show 0<b+(a+r+1) by omega) pos
  have t := k (by omega)
  have f := (z 0 (by omega)).2.2.1
  simp only [Nat.add_zero] at f
  omega

theorem eastLower (D : Game S g a r b) (pa : 2≤a) (ar : a≤r) (big : a+r+1≤b)
    {p : Nat} (pu : Pure g p) : r-a+1≤b%(a+r+1) := by
  apply Nat.le_of_not_gt
  intro l
  have no := missing D pa ar big (by omega) p pu.1
  have z : Z g 0=3 := by
    have zz := Dly.Game.bitZ3 D 0
    have xx := Dly.Game.bitX3 D 0
    have yy := Dly.Game.bitY3 D 0
    have pr := D.pr;have pb := D.pb
    omega
  apply no
  unfold Z at *
  rw [show 13*((b+(a+r+1))*p)=p*(13*(b+(a+r+1))) by ac_rfl,Nat.add_comm,
    times (show From g p 0 from fun i _ => pu.2 i) _ _ (by omega)]
  exact z
end Bands
end Cls
