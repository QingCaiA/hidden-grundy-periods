import SmallRows
import Schedule6
namespace ZSix
open PureGame PureGame.Rigidity Delay Seven Oct Schedule
set_option maxHeartbeats 2200000
variable {S : Nat → Prop} {g : Nat → Nat} {a b r i j : Nat}
namespace TwoFour
variable (D : TwoFour S g a r b)
include D

theorem vals (i : Nat) (ok : i<b ∨ Fit a r b) :
    (X g i=3 ↔ x a r i) ∧ (Y g i=3 ↔ y a r i) ∧
    (Z g i=3 ↔ z a r i) ∧ (W g i=3 ↔ w a r i) := by
  have pa := D.ha.1;have pr := D.hr;have rb := D.rb
  induction i using Nat.strongRecOn with
  | ind i ih =>
    have prev (j) (l : j<i) := ih j l (ok.imp_left (fun t => by omega))
    have one (d) (h : 0<d) :
        (seen (fun k => X g k=3) i d ↔ d≤i ∧ x a r (i-d)) ∧
        (seen (fun k => Y g k=3) i d ↔ d≤i ∧ y a r (i-d)) ∧
        (seen (fun k => Z g k=3) i d ↔ d≤i ∧ z a r (i-d)) ∧
        (seen (fun k => W g k=3) i d ↔ d≤i ∧ w a r (i-d)) := by
      unfold seen
      by_cases l : d≤i
      · obtain ⟨t,u,v,f⟩ := prev (i-d) (by omega)
        simp only [t,u,v,f,and_self,iff_self]
      simp [l]
    have u := one 1 (by decide)
    have v := one a pa
    have f := one r pr
    have e := one b (by omega)
    have xx : X g i=3 ↔ x a r i := by
      rw [D.rowX,v.2.2.1,u.2.1];exact (singleX pa pr i).symm
    have yy : Y g i=3 ↔ y a r i := by
      rw [D.rowY,xx,v.2.2.2,u.2.2.1];exact (singleY pa pr i).symm
    have ez (le : b≤i) := extra pa pr rb (ok.resolve_left (by omega)) le
    have zz : Z g i=3 ↔ z a r i := by
      rw [D.rowZ,yy,u.2.2.2,f.1,e.1]
      refine ⟨fun h => (singleZ pa pr i).mpr (fun k => h (k.imp_right (fun m => m.imp_right Or.inl))),?_⟩
      intro h l
      have n := (singleZ pa pr i).mp h
      rcases l with m|m|m|⟨le,j⟩
      · exact n (.inl m)
      · exact n (.inr (.inl m))
      · exact n (.inr (.inr m))
      exact (ez le).1 h j
    refine ⟨xx,yy,zz,?_⟩
    rw [D.rowW,zz,f.2.1,e.2.1]
    refine ⟨fun h => (singleW pa pr i).mpr (fun k => h (k.imp_right Or.inl)),?_⟩
    intro h l
    have n := (singleW pa pr i).mp h
    rcases l with m|m|⟨le,j⟩
    · exact n (.inl m)
    · exact n (.inr m)
    exact (ez le).2 h j

theorem origin (i) (lt : i<r) : Z g i=3 := by
  have := D.rb
  apply (D.vals i (.inl (by omega))).2.2.1.mpr
  unfold z
  rw [Nat.mod_eq_of_lt (show i<a+r+1 by omega)]
  split <;> omega

theorem copy : ∃ n, a+b+2<n ∧ n%(a+r+1)=0 ∧ ∀ i c, g (13*(n+i)+c)=g (13*i+c) := by
  obtain ⟨p,hp⟩ := D.cycle
  let t := (a+r+1)*(a+b+3)
  have mid := Nat.le_mul_of_pos_left (a+b+3) (show 0<a+r+1 by omega)
  have l := Nat.le_mul_of_pos_left t hp.1
  refine ⟨p*t,by unfold t at *;omega,?_,?_⟩
  · unfold t
    rw [← Nat.mul_assoc,Nat.mul_comm p (a+r+1),Nat.mul_assoc,Nat.mul_mod_right]
  intro i c
  rw [Nat.mul_add,←Nat.mul_assoc,Nat.mul_comm 13 p,Nat.mul_assoc,
    Nat.add_assoc,Nat.add_comm]
  exact times (show From g p 0 from fun n _ => hp.2 n) _ _ (by omega)

theorem fit : Fit a r b ∨ (2≤r ∧ r<a ∧ b%(a+r+1)=r-1) := by
  by_cases k : a=1
  · exact .inl (.inl k)
  have pa := D.ha.1;have pr := D.hr;have rb := D.rb
  obtain ⟨n,ln,_,cp⟩ := D.copy
  by_cases long : a≥n
  · have h : X g (n-1)=3 := (before D.toBoard D.ha (by omega)).1
    have ne := (D.four D.fu (i:=n-1) (j:=n+(r-1)) (by omega)).1
    unfold Z at ne
    rw [cp] at ne
    exact False.elim (ne (h.trans (D.origin (r-1) (by omega)).symm))
  have x1 : X g (n-1)≠3 := by
    have ne := (D.four D.fu (i:=n-1) (j:=n+(r-1)) (by omega)).1
    unfold Z at ne;rw [cp] at ne
    exact fun h => ne (h.trans (D.origin (r-1) (by omega)).symm)
  have y1 : Y g (n-1)≠3 := by
    have ne := (D.left D.short (by decide) (i:=n-1) (j:=n+0) (by omega)).1
    unfold X at ne;rw [cp] at ne
    exact fun h => ne (h.trans (before D.toBoard D.ha (i:=0) pa).1.symm)
  have z2 : Z g (n-2)≠3 := by
    have ne := (D.nine D.ha (i:=n-2) (j:=n+(a-2)) (by omega)).1
    unfold X at ne;rw [cp] at ne
    exact fun h => ne (h.trans (before D.toBoard D.ha (i:=a-2) (by omega)).1.symm)
  have y2 : Y g (n-2)=3 := by
    have u := D.rowX (n-1);have v := D.rowY (n-1)
    unfold seen at u v
    rw [show n-1-1=n-2 by omega] at u v
    have := D.line (n-1-a)
    omega
  have zn (d) (lo : 2≤d) (da : d≤a) (dr : d≤r ∨ d=2) : Y g (n-d)=3 := by
    by_cases e : d=2
    · rwa [e]
    have xx (t) (pt : 0<t) (tr : t≤r) : X g (n-t)≠3 := by
      have ne := (D.four D.fu (i:=n-t) (j:=n+(r-t)) (by omega)).1
      unfold Z at ne;rw [cp] at ne
      exact fun h => ne (h.trans (D.origin (r-t) (by omega)).symm)
    have xn := xx d (by omega) (by omega)
    have xp := xx (d-1) (by omega) (by omega)
    have z : Z g (n-d-1)≠3 := by
      by_cases t : d<a
      · have ne := (D.nine D.ha (i:=n-d-1) (j:=n+(a-d-1)) (by omega)).1
        unfold X at ne;rw [cp] at ne
        exact fun h => ne (h.trans (before D.toBoard D.ha (i:=a-d-1) (by omega)).1.symm)
      have f := D.rowY (n-1)
      unfold seen at f
      rw [show n-1-1=n-2 by omega] at f
      rw [show n-d-1=n-1-a by omega]
      have := D.line (n-1-a)
      omega
    have u := D.rowX (n-(d-1));have v := D.rowY (n-d)
    unfold seen at u v
    rw [show n-(d-1)-1=n-d by omega] at u
    have ne := D.left D.short (by decide) (i:=n-d-a) (j:=n-(d-1)-a) (by omega)
    omega
  apply align pa pr rb
  intro d lo da dr h
  have ne := (D.four D.fv (i:=n-d) (j:=n+(b-d)) (by omega)).2
  unfold W at ne;rw [cp] at ne
  exact ne ((zn d lo da dr).trans ((D.vals (b-d) (.inl (by omega))).2.2.2.mpr h).symm)
end TwoFour
end ZSix
