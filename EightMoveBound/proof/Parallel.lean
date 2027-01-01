import Train
namespace Dly
open PureGame PureGame.Rigidity Delay Seven ZSix
set_option maxHeartbeats 2400000
variable {S : Nat → Prop} {g : Nat → Nat} {a r b i j k m d n t h : Nat}

open ZSix.Schedule

theorem unitBlock (D : Mixed11 S g a r b) (ra : r<a) (e : b=a+d)
    (wide : 2*r≤b) (dr : d+2≤r) : False := by
  have pr := D.hr
  have pair (i) : Train.Block g a r (i*(a+r)) d := by
    induction i with
    | zero =>
      rw [Nat.zero_mul]
      exact Train.forge D ra Train.borderZero (t:=0) ⟨by omega,by omega,.inl rfl,.inl rfl⟩
    | succ i ih =>
      have h := Train.rim pr ra ih
      have j : Train.span a r d=a+r := by simp [Train.span,show d≠r by omega]
      rw [j] at h
      rw [Nat.succ_mul]
      apply Train.forge D ra h (t:=i*(a+r)+(a+r))
      exact ⟨by omega,by omega,.inr ⟨_,_,ih,by rw [j],by omega⟩,.inl rfl⟩
  obtain ⟨n,large,c,p⟩ := copy D (a+r) (by omega) (a+r)
  have y : Y g (b-(d+1))=4 := (before D.toBoard D.ha (by omega)).2.1
  have z := previous D p (by omega : 0<d+1) (by omega) (by omega) (by omega) y
  obtain ⟨k,m⟩ := Nat.dvd_of_mod_eq_zero c
  have h : 0<k := by by_cases v : k=0; · rw [v,Nat.mul_zero] at m;omega
                     omega
  have f := pair (k-1)
  have w : (k-1)*(a+r)+(a+r)=n := by
    rw [←Nat.succ_mul,show (k-1).succ=k by omega,Nat.mul_comm];exact m.symm
  have := Train.spanRange a r d
  have u := (f.zz (n-(d+1)-a) (by omega) (by omega)).mpr (by omega)
  omega

/-- The fifth long edge is invisible to colour 3 at both of these residues. -/
theorem alignedBits (D : Mixed11 S g a r b) (ra : r<a)
    (m : b%(a+r+1)=0 ∨ b%(a+r+1)=a+r) (i) :
    (X g i=3 ↔ i%(a+r+1)<a) ∧
    (Y g i=3 ↔ a≤i%(a+r+1) ∧ i%(a+r+1)<a+r) ∧
    (Z g i=3 ↔ i%(a+r+1)<r) ∧
    (W g i=3 ↔ r≤i%(a+r+1) ∧ i%(a+r+1)<a+r) := by
  have pa := D.ha.1;have pr := D.hr;have pb := D.hb
  have G := gameOf D
  have calc0 (i) : (X g i=3 ↔ x a r i) ∧ (Y g i=3 ↔ y a r i) ∧
      (Z g i=3 ↔ z a r i) ∧ (W g i=3 ↔ w a r i) := by
    induction i using Nat.strongRecOn with
    | ind i ih =>
      have prev (d) (p : 0<d) :
          ((d≤i ∧ X g (i-d)=3) ↔ d≤i ∧ x a r (i-d)) ∧
          ((d≤i ∧ Y g (i-d)=3) ↔ d≤i ∧ y a r (i-d)) ∧
          ((d≤i ∧ Z g (i-d)=3) ↔ d≤i ∧ z a r (i-d)) ∧
          ((d≤i ∧ W g (i-d)=3) ↔ d≤i ∧ w a r (i-d)) := by
        by_cases q : d≤i
        · obtain ⟨e,f,h,k⟩ := ih (i-d) (by omega)
          simp only [e,f,h,k,iff_self,and_self]
        simp [q]
      have u := prev 1 (by decide)
      have v := prev a pa
      have t := prev r pr
      have l := prev b pb
      have extra (e : b≤i) : (y a r i → ¬x a r (i-b)) ∧ (z a r i → ¬y a r (i-b)) ∧
          (w a r i → ¬z a r (i-b)) := by
        clear u v t l
        have := Schedule.move (L:=a+r+1) (by omega) e
        have := Nat.mod_lt i (show 0<a+r+1 by omega)
        have := Nat.mod_lt (i-b) (show 0<a+r+1 by omega)
        simp only [x,y,z,w,ite_eq_right (show a≠1 by omega),ite_eq_left ra,Nat.max_eq_left (show r+1≤a by omega)]
        omega
      have xx : X g i=3 ↔ x a r i := by
        rw [G.bitX3,v.2.2.1,u.2.1];exact (singleX pa pr i).symm
      have yy : Y g i=3 ↔ y a r i := by
        rw [G.bitY3,xx,v.2.2.2,u.2.2.1,l.1,←or_assoc,←or_assoc]
        rw [not_or,or_assoc,←singleY pa pr i]
        exact ⟨And.left,fun h => ⟨h,fun e => (extra e.1).1 h e.2⟩⟩
      have zz : Z g i=3 ↔ z a r i := by
        rw [G.bitZ3,yy,u.2.2.2,t.1,l.2.1,←or_assoc,←or_assoc]
        rw [not_or,or_assoc,←singleZ pa pr i]
        exact ⟨And.left,fun h => ⟨h,fun e => (extra e.1).2.1 h e.2⟩⟩
      refine ⟨xx,yy,zz,?_⟩
      rw [G.bitW3,zz,t.2.1,l.2.2.1,←or_assoc,not_or,←singleW pa pr i]
      exact ⟨And.left,fun h => ⟨h,fun e => (extra e.1).2.2 h e.2⟩⟩
  simpa [x,y,z,w,show a≠1 by omega,ra,Nat.max_eq_left (show r+1≤a by omega)] using calc0 i

theorem minusOne (D : Mixed11 S g a r b) (ra : r<a) (m : b%(a+r+1)=a+r) : False := by
  have pr := D.hr
  obtain ⟨n,l,h,pu⟩ := copy D (a+r+1) (by omega) (a+r+b)
  have endc := (FifthMask.mark D (t:=n) (by omega) pu).2.2.2.2.2
  have ph : (n-1)%(a+r+1)=a+r := by
    have := Schedule.step (by omega : 1<a+r+1) n;omega
  have z := (alignedBits D ra (.inr m) (n-1-b)).2.2.1
  have y := (alignedBits D ra (.inr m) (n-1-r)).2.1
  have := Schedule.move (i:=n-1) (d:=b) (L:=a+r+1) (by omega) (by omega)
  have := Schedule.step (show r<a+r+1 by omega) (n-1)
  have := Nat.mod_lt (n-1-b) (show 0<a+r+1 by omega)
  have := Nat.mod_lt (n-1-r) (show 0<a+r+1 by omega)
  omega
end Dly
