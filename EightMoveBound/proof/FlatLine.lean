import EastGap
namespace Dly
open PureGame PureGame.Rigidity Delay Seven ZSix
set_option maxHeartbeats 2400000
variable {S : Nat → Prop} {g : Nat → Nat} {a r b i j k m d n t h : Nat}

theorem lineBits (D : Mixed11 S g a r b) (ar : a≤r) (pa : 2≤a) (be : b=a+r) (i) :
    let m := i%(a+r+1)
    (X g i=3 ↔ m<a) ∧ (Y g i=3 ↔ r<m ∧ m<a+r) ∧
    (Z g i=3 ↔ m<r) ∧ (W g i=3 ↔ r≤m ∧ m<a+r) := by
  have G := gameOf D
  let J := a+r+1
  induction i using Nat.strongRecOn with
  | ind i ih =>
    have one (d) (hd : 0<d) :
        let q := (i-d)%J
        ((d≤i ∧ X g (i-d)=3) ↔ d≤i ∧ q<a) ∧
        ((d≤i ∧ Y g (i-d)=3) ↔ d≤i ∧ r<q ∧ q<a+r) ∧
        ((d≤i ∧ Z g (i-d)=3) ↔ d≤i ∧ q<r) ∧
        ((d≤i ∧ W g (i-d)=3) ↔ d≤i ∧ r≤q ∧ q<a+r) := by
      by_cases e : d≤i
      · obtain ⟨h,l,f,m⟩ := ih (i-d) (by omega)
        simp only [h,l,f,m,iff_self,and_self,J]
      simp [e]
    have info (d) (lt : d<J) :
        (d≤i ∨ i%J=i) ∧ (i-d)%J<J ∧
        (i<d ∨ (i-d)%J+d=i%J ∨ (i-d)%J+d=i%J+J) := by
      exact ⟨by by_cases e : d≤i;exact .inl e;exact .inr (Nat.mod_eq_of_lt (by omega)),
        Nat.mod_lt _ (by omega),Schedule.step lt i⟩
    have t := Nat.mod_lt i (show 0<J by unfold J;omega)
    have u := one 1 (by decide);have v := one a (by omega);have w := one r (by omega)
    have i1 := info 1 (by unfold J;omega)
    have ia := info a (by unfold J;omega)
    have ir := info r (by unfold J;omega)
    have ib := info b (by unfold J;omega)
    have f := one b (by omega)
    have x : X g i=3 ↔ i%J<a := by
      rw [G.bitX3,v.2.2.1,u.2.1];clear u v w f;unfold J at *;omega
    have y : Y g i=3 ↔ r<i%J ∧ i%J<a+r := by
      rw [G.bitY3,x,v.2.2.2,u.2.2.1,f.1];clear u v w f x;unfold J at *;omega
    have z : Z g i=3 ↔ i%J<r := by
      rw [G.bitZ3,y,u.2.2.2,w.1,f.2.1];clear u v w f x y;unfold J at *;omega
    refine ⟨x,y,z,?_⟩
    rw [G.bitW3,z,w.2.1,f.2.2.1];clear u v w f x y z;unfold J at *;omega

theorem noLine (D : Mixed11 S g a r b) (ar : a≤r) (pa : 2≤a) (be : b=a+r) : False := by
  let J := a+r+1
  have G := gameOf D
  have bits := lineBits D ar pa be
  have low (i) (u : i%J≤r-a) : W g i=4 := by
    induction i using Nat.strongRecOn with
    | ind i ih =>
      have z := (bits i).2.2.1.mpr (show i%J<r by omega)
      have w : W g i≠3 := fun e => (D.line i).2.2.2.2.2.2 (z.trans e.symm)
      rw [G.bitW4]
      refine ⟨w,?_⟩
      rintro (e|⟨d,e⟩|⟨d,e⟩)
      · omega
      · have m : (i-r)%J=i%J+a+1 := by
          have := Schedule.step (show r<J by unfold J;omega) i
          have := Nat.mod_lt (i-r) (show 0<J by unfold J;omega)
          unfold J at *;omega
        by_cases v : r<(i-r)%J
        · have y := (bits (i-r)).2.1.mpr (show r<(i-r)%J ∧ (i-r)%J<a+r by omega)
          omega
        have step := Schedule.step (show a<J by unfold J;omega) (i-r)
        have f := Nat.mod_lt (i-r-a) (show 0<J by unfold J;omega)
        have lt := Nat.mod_le (i-r) J
        have p : (i-r-a)%J≤r-a := by unfold J at *;omega
        have k := ih (i-r-a) (by omega) p
        exact (D.nine D.ha (i:=i-r-a) (j:=i-r) (by omega)).2 (k.trans e.symm)
      have t := Schedule.step (show b<J by unfold J;omega) i
      have l := Nat.mod_lt (i-b) (show 0<J by unfold J;omega)
      have z' := (bits (i-b)).2.2.1.mpr (by unfold J at *;omega)
      omega
  obtain ⟨n,ln,p,pu⟩ := copy D J (by unfold J;omega) (b+J)
  have c := (FifthMask.mark D (t:=n) (by omega) pu).2.2.2.2.2
  have f : (n-1-r)%J=a := by
    have := Schedule.step (show 1+r<J by unfold J;omega) n
    rw [Nat.sub_sub];unfold J at *;omega
  have s := (bits (n-1-r)).2.1
  have t := Schedule.step (show a<J by unfold J;omega) (n-1-r)
  have l := Nat.mod_lt (n-1-r-a) (show 0<J by unfold J;omega)
  have w := low (n-1-r-a) (by unfold J at *;omega)
  have y := (D.nine D.ha (i:=n-1-r-a) (j:=n-1-r) (by unfold J at *;omega)).2
  unfold J at *;omega
end Dly
