import Mixed11
namespace ZSix
open PureGame PureGame.Rigidity Delay Seven Oct
set_option maxHeartbeats 2500000
variable {S : Nat → Prop} {g : Nat → Nat} {a b r i j d : Nat}
namespace Mixed11
variable (D : Mixed11 S g a r b)
include D

theorem short : S (13*1-2) := (D.ps _).mpr (.inl (by decide))

theorem head (hi : i<r) : Y g i≠3 ∧ Z g i=3 ∧ W g i=4 := by
  have pa := D.ha.1;have pr := D.hr;have pb := D.hb
  induction i using Nat.strongRecOn with
  | ind i ih =>
    have t := D.line i
    have prev : 1≤i → Z g (i-1)=3 ∧ W g (i-1)=4 :=
      fun _ => (ih (i-1) (by omega) (by omega)).2
    have far : b≤i → Y g (i-b)≠3 ∧ Z g (i-b)=3 ∧ W g (i-b)=4 :=
      fun _ => ih (i-b) (by omega) (by omega)
    have y : Y g i≠3 := by
      by_cases e : 1≤i
      · have := D.left D.short (by decide) (Nat.sub_add_cancel e)
        have := prev e
        omega
      have q : Y g i=4 := (before D.toBoard D.ha (by omega)).2.1
      omega
    have z : Z g i=3 := by
      by_cases k : Z g i=3
      · exact k
      have h := D.getZ (i:=i) (Nat.le_refl 3) (by omega)
      by_cases l : b≤i
      · have := far l
        have := prev (by omega)
        omega
      by_cases m : 1≤i
      · have := prev m;omega
      omega
    refine ⟨y,z,?_⟩
    by_cases l : W g i≤4
    · omega
    have h := D.getW (i:=i) (k:=4) (by decide) (by omega)
    by_cases m : b≤i
    · have := far m;omega
    omega

/-- A joint test of two consecutive negative rows. -/
theorem boundary (hd : 1≤d) (dr : d<r) (db : d<b) :
    ¬(Y g (b-d)=4 ∧ Z g (b-d-1)=3) := by
  rintro ⟨y,z⟩
  obtain ⟨p,hp⟩ := D.cycle
  let n := p*(b+a+2)
  have ln : b+a+2≤n := Nat.le_mul_of_pos_left _ hp.1
  have cp (i c) : g (13*(n+i)+c)=g (13*i+c) := by
    unfold n
    rw [Nat.mul_add,←Nat.mul_assoc,Nat.mul_comm 13 p,Nat.mul_assoc,Nat.add_assoc,Nat.add_comm]
    exact times (show From g p 0 from fun i _ => hp.2 i) _ _ (by omega)
  have xx := (D.four D.su (i:=n-d) (j:=n+(r-d)) (by omega)).1
  have xy := (D.right D.sv (i:=n-d) (j:=n+(b-d)) (by omega)).1
  have yx := (D.four D.su (i:=n-d-1) (j:=n+(r-d-1)) (by omega)).2
  have yy := (D.right D.sv (i:=n-d-1) (j:=n+(b-d-1)) (by omega)).2.1
  unfold Z at xx yy;unfold Y at xy;unfold W at yx
  rw [cp] at xx xy yx yy
  have u : Z g (r-d)=3 := (D.head (i:=r-d) (by omega)).2.1
  have v : W g (r-d-1)=4 := (D.head (i:=r-d-1) (by omega)).2.2
  have x3 : X g (n-d)≠3 := fun e => xx (e.trans u.symm)
  have x4 : X g (n-d)≠4 := fun e => xy (e.trans y.symm)
  have y3 : Y g (n-d-1)≠3 := fun e => yy (e.trans z.symm)
  have y4 : Y g (n-d-1)≠4 := fun e => yx (e.trans v.symm)
  have := D.line (n-d)
  have := D.getX (i:=n-d) (Nat.le_refl 3) (by omega)
  have := D.getX (i:=n-d) (k:=4) (by decide) (by omega)
  omega

theorem strip (pa : 2≤a) (pr : 2≤r) (pb : 2≤b) : a+r≤b+1 ∨ 2*r≤b := by
  by_cases k : a+r≤b+1 ∨ 2*r≤b
  · exact k
  let n := min b r-1
  have hn : 1≤n ∧ n<r ∧ n<b ∧ b-n<a ∧ b-n-1<r := by unfold n;omega
  exact False.elim (D.boundary hn.1 hn.2.1 hn.2.2.1
    ⟨(before D.toBoard D.ha hn.2.2.2.1).2.1,(D.head hn.2.2.2.2).2.1⟩)

theorem aligned (e : b+1=a+r) : Pure g (13*(a+r)) := by
  have pa := D.ha.1;have pr := D.hr
  apply D.close (by omega)
  · intro s ss
    have h := (D.ps s).mp ss
    simp [eleven] at h;omega
  intro i j c d s hi hj lc ld ss eq
  unfold Live at lc ld
  rcases (D.ps s).mp ss with h|h|h|h
  · simp [eleven] at h
    exact Ne.symm (along D.mex D.sv (by omega))
  · exact Ne.symm (along D.mex D.su (by omega))
  · exact Ne.symm (along D.mex D.ha.2.1 (by omega))
  exact Ne.symm (along D.mex D.short (by omega))
end Mixed11
end ZSix
