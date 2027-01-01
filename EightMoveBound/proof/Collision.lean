import OrbitTiles
namespace Cls
namespace Tile
open PureGame Delay Dly ZSix
set_option maxHeartbeats 1800000
variable {S : Nat → Prop} {g : Nat → Nat} {a r u q i s b T : Nat}

theorem front (st : Setup a r u T b) (h : Band g a r u T s) : Full g a r u s 0 := by
  have sz := st.size
  have t := h 0 (Nat.dvd_zero _) (Nat.zero_le _)
  simpa [tag,show 0≠T by omega] using t

theorem second (st : Setup a r u T b) (h : Band g a r u T s) :
    ∃ c, (c=1 ∨ (c=3 ∧ r=a)) ∧ Full g a r u (s+(a+r+1)) c := by
  have sz := st.size;have mo := st.more;have ar := st.ok.2.1
  refine ⟨_,?_,h (a+r+1) (Nat.dvd_refl _) sz⟩
  unfold tag
  repeat first | split | omega

theorem third (h : Band g a r u T s) (big : 2*(a+r+1)≤T) :
    ∃ c, (c=2 ∨ c=3) ∧ Full g a r u (s+2*(a+r+1)) c := by
  refine ⟨_,?_,h _ (Nat.dvd_mul_left _ _) big⟩
  unfold tag
  repeat first | split | omega

theorem zStart (D : Game S g a r b) (st : Setup a r u T b) (l : a<r) :
    Z g (a+r+1+1)=5 := by
  have ok := st.ok
  have e := st.step; have sz := st.more l
  unfold Sound at ok
  have h := orbit D st 0
  rw [Nat.mul_zero] at h
  have f := front st h
  obtain ⟨c,k,t⟩ := second st h
  rw [show c=1 by omega,Nat.zero_add] at t
  have w := (t 0 (by unfold len;omega)).2.2.2.2.2.2.1
  have y := (t 1 (by unfold len;omega)).2.2.2.1
  have x := (f (a+2) (by unfold len;omega)).2.1
  simp [w3,y4,x4] at w y x
  have p := D.mexZ (a+r+1+1)
  simp only [Mex,Zones.lag,Zones.join,mark,Nat.add_sub_cancel,
    show a+r+1+1-r=a+2 by omega] at p
  have := p.2.2 5 (by decide)
  omega

theorem zDiag (D : Game S g a a b) (st : Setup a a u T b) : Z g a=5 := by
  have ok := st.ok
  have e := st.step;have sz := st.size
  unfold Sound at ok
  have h := orbit D st 0
  rw [Nat.mul_zero] at h
  have f := front st h
  have w := (f (a-1) (by unfold len;omega)).2.2.2.2.2.2.2
  have y := (f (a-1) (by unfold len;omega)).2.2.2.1
  have x := (f 0 (by unfold len;omega)).1
  have z := (f 0 (by unfold len;omega)).2.2.2.2.1
  simp [w4,y4,x3,z3] at w y x z
  have xx : X g a=5 := by
    have p := D.mexX a
    simp only [Mex,Zones.lag,Zones.join,mark,Nat.sub_self] at p
    have h5 := p.2.2 5 (by decide)
    omega
  have no : Y g a≠5 := by
    intro y5; exact (D.mexY a).2.1 (.inl (.inl (.inl (xx.trans y5.symm))))
  have m := D.mexZ a
  simp only [Mex,Zones.lag,Zones.join,mark,Nat.sub_self] at m
  have ht := m.2.2 5 (by decide)
  omega

theorem yNext (D : Game S g a r b) (st : Setup a r u T b) (l : a<r)
    (h : Band g a r u T s) (old : s=0 ∨ ∃ t, s=t+(b+(a+r+1)) ∧ Band g a r u T t) :
    Y g (s+2*(a+r+1)+1)=5 := by
  have ok := st.ok; have e := st.step;have sz := st.more l
  unfold Sound at ok
  obtain ⟨c,k,t⟩ := second st h
  rw [show c=1 by omega] at t
  have w := (t (r+2) (by unfold len;omega)).2.2.2.2.2.2.1
  simp [w3] at w
  have small : b≤s+2*(a+r+1)+1 →
      X g (s+2*(a+r+1)+1-b)=3 ∨ X g (s+2*(a+r+1)+1-b)=4 := by
    intro hb
    rcases old with z|⟨v,sv,pre⟩
    · omega
    rw [show s+2*(a+r+1)+1-b=v+2*(a+r+1)+(a+r+1+1) by omega]
    by_cases endp : 2*(a+r+1)=T
    · have mt := pre _ st.steps (Nat.le_refl _)
      rw [show tag a r T T=3 by simp [tag],←endp] at mt
      have x := (mt (a+r+1+1) (by simp [len,extra];omega)).2.1
      simp [x4] at x;omega
    have q : 3*(a+r+1)≤T := by
      have := Nat.le_of_dvd (by omega) (Nat.dvd_sub st.steps (show a+r+1∣2*(a+r+1) from Nat.dvd_mul_left _ _))
      omega
    have mt := pre _ (show a+r+1∣3*(a+r+1) from Nat.dvd_mul_left _ _) q
    have x := (mt 1 (by unfold len;omega)).1
    rw [show v+2*(a+r+1)+(a+r+1+1)=v+3*(a+r+1)+1 by omega]
    left;apply x.mpr
    unfold x3 tag
    repeat first | split | omega
  obtain ⟨d,dd,f⟩ := third h sz
  have z := (f 0 (by unfold len;omega)).2.2.2.2.2.1
  have x := (f 1 (by unfold len;omega)).1
  have x0 : X g (s+2*(a+r+1)+1)=3 := x.mpr (by unfold x3;omega)
  have z0 : Z g (s+2*(a+r+1))=4 := z.mpr (by unfold z4;omega)
  clear x z
  have p := D.mexY (s+2*(a+r+1)+1)
  simp only [Mex,Zones.lag,Zones.join,mark,Nat.add_sub_cancel,
    show s+2*(a+r+1)+1-a=s+(a+r+1)+(r+2) by omega] at p
  have ht := p.2.2 5 (by decide)
  omega

theorem yDiag (D : Game S g a a b) (st : Setup a a u T b)
    (h : Band g a a u T s) (old : s=0 ∨ ∃ t, s=t+(b+(a+a+1)) ∧ Band g a a u T t) :
    Y g (s+(a+a+1)+a)=5 := by
  have ok := st.ok;have e := st.step;have sz := st.size
  unfold Sound at ok
  obtain ⟨c,k,t⟩ := second st h
  have w := (t 0 (by unfold len;omega)).2.2.2.2.2.2.2
  have z := (t (a-1) (by unfold len;omega)).2.2.2.2.1
  have x := (t a (by unfold len;omega)).1
  have xx : X g (s+(a+a+1)+a)=3 := x.mpr (by unfold x3;omega)
  have zz : Z g (s+(a+a+1)+(a-1))=3 := z.mpr (by unfold z3;omega)
  have ww : W g (s+(a+a+1))=4 := w.mpr (by unfold w4;omega)
  clear x z w
  have small : b≤s+(a+a+1)+a → X g (s+(a+a+1)+a-b)=3 := by
    intro hb
    by_cases endp : a+a+1=T
    · have f := front st h
      have xx := (f (a-u) (by unfold len;omega)).1
      rw [show s+(a+a+1)+a-b=s+(a-u) by omega]
      apply xx.mpr;simp [x3];omega
    have q : 2*(a+a+1)≤T := by
      have := Nat.le_of_dvd (by omega) (Nat.dvd_sub st.steps (Nat.dvd_refl _))
      omega
    rcases old with j|⟨v,sv,pre⟩
    · omega
    obtain ⟨d,dd,f⟩ := third pre q
    rw [show s+(a+a+1)+a-b=v+2*(a+a+1)+a by omega]
    apply (f a (by unfold len;omega)).1.mpr
    unfold x3;omega
  have p := D.mexY (s+(a+a+1)+a)
  simp only [Mex,Zones.lag,Zones.join,mark,Nat.add_sub_cancel,
    show s+(a+a+1)+a-1=s+(a+a+1)+(a-1) by omega] at p
  have ht := p.2.2 5 (by decide)
  omega

theorem collision (D : Mixed11 S g a r b) (st : Setup a r u T b) : False := by
  obtain ⟨n,pos,md,p⟩ := Dly.copy D (b+(a+r+1)) (by omega) 0
  obtain ⟨k,eq⟩ := Nat.dvd_of_mod_eq_zero md
  let V := b+(a+r+1)
  have G := gameOf D
  cases k with
  | zero => rw [Nat.mul_zero] at eq;omega
  | succ k =>
    rw [Nat.mul_succ] at eq
    have h := orbit G st k
    have old : V*k=0 ∨ ∃ t, V*k=t+V ∧ Band g a r u T t := by
      cases k with
      | zero => exact .inl (Nat.mul_zero _)
      | succ k => exact .inr ⟨_,Nat.mul_succ _ _,orbit G st k⟩
    have cp (j) : Z g (n+j)=Z g j := by
      unfold Z;rw [Nat.mul_add,Nat.add_assoc,Nat.add_comm,p.2]
    by_cases l : a<r
    · have y := yNext G st l h old
      have z := zStart G st l
      have ne := (D.right D.sv (i:=V*k+2*(a+r+1)+1) (j:=n+(a+r+1+1))
        (by unfold V;omega)).2.1
      rw [cp] at ne
      exact ne (y.trans z.symm)
    have ar := st.ok.2.1
    have same : r=a := by omega
    subst r
    have y := yDiag G st h old
    have z := zDiag G st
    have ne := (D.right D.sv (i:=V*k+(a+a+1)+a) (j:=n+a) (by unfold V;omega)).2.1
    rw [cp] at ne
    exact ne (y.trans z.symm)
end Tile
end Cls
