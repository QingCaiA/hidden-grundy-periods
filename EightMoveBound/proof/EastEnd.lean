import Collision
import EastCut
import DiagonalCut
import EastPrefix
namespace Cls
namespace Last
open PureGame Delay Seven ZSix Dly
set_option maxHeartbeats 1800000
variable {S : Nat → Prop} {g : Nat → Nat} {a r b m n s d : Nat}

theorem square (D : Mixed11 S g a a b) (pa : 2≤a) (big : a+a+1≤b)
    (mm : b%(a+a+1)=a+a) : False := by
  let J := 2*a+1
  have dv : J∣b+1 := by
    have h := Nat.mod_add_div b (a+a+1)
    refine ⟨b/(a+a+1)+1,?_⟩
    rw [Nat.mul_succ, show J=a+a+1 by unfold J;omega]
    omega
  obtain ⟨t,u,v,p⟩ := Dly.copy D J (by unfold J;omega) b
  have td := Nat.dvd_of_mod_eq_zero v
  have ub : J≤t := Nat.le_of_dvd (by omega) td
  have f {s : Nat} (h : J∣s) := Square.block (Dly.gameOf D) pa (by omega) dv h
  have y := (f (Nat.dvd_sub td (Nat.dvd_refl _))).2.2.1
  have w := (f (Nat.dvd_sub td dv)).2.1
  have z := (D.line (t-(b+1))).2.2.2.2.2.2
  have y3 := ((f (Nat.dvd_sub td (Nat.dvd_refl _))).1 a (by omega)).2.2.1
  have l := FifthMask.mark D (by omega) p
  rw [show t-1-a=t-J+a by unfold J at *;omega,show t-1-b=t-(b+1) by omega] at l
  omega

theorem prevChain (D : Mixed11 S g 2 r b) (big : 2+r+1≤b)
    (pd : 1≤d) (dr : d≤r) (z : Z g (b-d-1)=3) : W g (b-r-2)≠3 := by
  obtain ⟨t,u,_,p⟩ := Dly.copy D 1 (by decide) b
  have cp (i c : Nat) : g (13*(t+i)+c)=g (13*i+c) := by
    rw [Nat.mul_add,Nat.add_assoc,Nat.add_comm,p.2]
  have force (e) (lo : d≤e) (up : e≤r) : Z g (t-e-2)=3 := by
    induction e with
    | zero => omega
    | succ e ih =>
      by_cases same : e+1=d
      · rw [same]
        have xn := (D.four D.su (i:=t-d) (j:=t+(r-d)) (by omega)).1
        have yn := (D.right D.sv (i:=t-d-1) (j:=t+(b-d-1)) (by omega)).2.1
        unfold Z at xn yn
        rw [cp] at xn yn
        have z0 := (D.head (i:=r-d) (by omega)).2.1
        have x := D.getX (i:=t-d) (k:=3) (by decide)
        have l := (D.line (t-d)).1
        unfold Z at z0 z
        omega
      · have k := ih (by omega) (by omega)
        have xn := (D.four D.su (i:=t-(e+1)) (j:=t+(r-(e+1))) (by omega)).1
        unfold Z at xn
        rw [cp] at xn
        have z0 := (D.head (i:=r-(e+1)) (by omega)).2.1
        unfold Z at z0
        have x := D.getX (i:=t-(e+1)) (k:=3) (by decide)
        have l := (D.line (t-(e+1))).1
        have y := (D.line (t-e-2)).2.2.2.2.2.1
        rw [show t-(e+1)-1=t-e-2 by omega] at x
        omega
  have eq := (D.right D.sv (i:=t-r-2) (j:=t+(b-r-2)) (by omega)).2.2
  unfold W at eq
  rw [cp] at eq
  exact fun h => eq ((force r dr (Nat.le_refl _)).trans h.symm)

theorem two (D : Mixed11 S g 2 r b) (pa : 2≤r) (big : 2+r+1≤b)
    (gt : r<b%(2+r+1)) (neq : r=2 → b%(2+r+1)≠2+r) : False := by
  have low := Nat.mod_lt b (show 0<2+r+1 by omega)
  have p := Dly.eastPre D (by decide) pa
  have v : b%(2+r+1)=r+1 ∨ (b%(2+r+1)=r+2 ∧ 2<r) := by omega
  have z (d : Nat) (h : b%(2+r+1)=r+d) (pd : 1≤d) (dr : d≤r) : W g (b-r-2)≠3 := by
    apply prevChain D big pd dr
    apply (p _ (by omega)).2.2.1.mpr
    have o := Schedule.step (show d+1<2+r+1 by omega) b
    have hd := Nat.mod_lt (b-(d+1)) (show 0<2+r+1 by omega)
    rw [show b-d-1=b-(d+1) by omega];omega
  have q := (p (b-r-2) (by omega)).2.2.2
  have o := Schedule.step (show r+2<2+r+1 by omega) b
  have hd := Nat.mod_lt (b-(r+2)) (show 0<2+r+1 by omega)
  have start := Schedule.early (n:=b-(r+2)) (L:=2+r+1)
  rw [show b-r-2=b-(r+2) by omega] at q
  rcases v with v|⟨v,l⟩
  · exact z 1 v (by decide) (by omega) (q.mpr (by omega))
  exact z 2 v (by decide) (by omega) (q.mpr (by omega))

theorem cut (D : Mixed11 S g a r b) (pa : 2≤a) (ar : a≤r) (big : a+r+1≤b)
    (pd : 0<d) (dr : d≤r) (mid : r+2<b%(a+r+1)+a-d ∨ r+2=b%(a+r+1)+a-d)
    (hi : b%(a+r+1)≤r+d) (ne : b%(a+r+1)≠r+d) : False := by
  have p := Dly.eastPre D pa ar
  apply FifthMask.block D pd dr (by omega)
  constructor
  · apply (p _ (by omega)).2.2.1.mpr
    have q := Schedule.step (show d+1<a+r+1 by omega) b
    have hd := Nat.mod_lt (b-(d+1)) (show 0<a+r+1 by omega)
    rw [show b-d-1=b-(d+1) by omega];omega
  apply (p _ (by omega)).2.2.2.mpr
  have q := Schedule.step (show d+a<a+r+1 by omega) b
  have hd := Nat.mod_lt (b-(d+a)) (show 0<a+r+1 by omega)
  have early := Schedule.early (n:=b-(d+a)) (L:=a+r+1)
  have := Nat.mod_lt b (show 0<a+r+1 by omega)
  rw [show b-d-a=b-(d+a) by omega];omega

theorem narrow (D : Mixed11 S g a r b) (pa : 2≤a) (ar : a≤r) (big : a+r+1≤b)
    (mr : b%(a+r+1)≠r) :
    r-a+1≤b%(a+r+1) ∧ b%(a+r+1)≤r-a+2 ∧ b%(a+r+1)<r := by
  obtain ⟨p,pu⟩ := D.cycle
  have lo := Bands.eastLower (Dly.gameOf D) pa ar big pu
  have ub := Nat.mod_lt b (show 0<a+r+1 by omega)
  have sq : r=a → b%(a+r+1)≠a+r := by
    intro e
    subst r
    exact square D pa big
  by_cases h : b%(a+r+1)<r
  · by_cases l : b%(a+r+1)≤r-a+2
    · omega
    exact False.elim (cut D pa ar big (d:=1) (by decide) (by omega) (by omega) (by omega) (by omega))
  by_cases aa : a=2
  · subst a;exact False.elim (two D ar big (by omega) sq)
  exact False.elim (cut D pa ar big (d:=b%(a+r+1)-r+1) (by omega) (by omega)
    (by omega) (by omega) (by omega))

theorem east (D : Mixed11 S g a r b) (pa : 2≤a) (ar : a≤r) (big : a+r+1≤b)
    (mr : b%(a+r+1)≠r)
    (off : a<r → b≠2*r+2 ∧ (3≤a → b≠2*r+3)) : False := by
  obtain ⟨l,h,v⟩ := narrow D pa ar big mr
  let m := b%(a+r+1)
  have dv : a+r+1∣b-m := ⟨b/(a+r+1),by
    have := Nat.mod_add_div b (a+r+1); unfold m;omega⟩
  have size := Nat.le_of_dvd (by unfold m;omega) dv
  apply Tile.collision D (u:=m-(r-a)) (T:=b-m)
  refine ⟨by unfold Tile.Sound m;omega,by unfold m;omega,dv,size,?_⟩
  intro t
  have k := off t
  have diff : b-m≠a+r+1 := by unfold m;omega
  have := Nat.le_of_dvd (by omega) (Nat.dvd_sub dv (Nat.dvd_refl _))
  omega
end Last
end Cls
