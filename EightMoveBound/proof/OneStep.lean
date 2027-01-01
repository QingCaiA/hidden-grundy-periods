import Origin
import Death
namespace Dly
open PureGame PureGame.Rigidity Delay Seven ZSix
set_option maxHeartbeats 2400000
variable {S : Nat → Prop} {g : Nat → Nat} {a r b i j k m d n t h : Nat}

theorem oneBits (D : Mixed11 S g a r 1) (ra : r<a) (pr : 2≤r) (i) :
    let m := i%(a+r+2)
    (X g i=3 ↔ m<a) ∧ (Y g i=3 ↔ a<m ∧ m≤a+r) ∧
    (Z g i=3 ↔ m<r) ∧ (W g i=3 ↔ r<m ∧ m≤a+r) := by
  have G := gameOf D
  let J := a+r+2
  induction i using Nat.strongRecOn with
  | ind i ih =>
    have one (d) (hd : 0<d) :
        let q := (i-d)%J
        ((d≤i ∧ X g (i-d)=3) ↔ d≤i ∧ q<a) ∧
        ((d≤i ∧ Y g (i-d)=3) ↔ d≤i ∧ a<q ∧ q≤a+r) ∧
        ((d≤i ∧ Z g (i-d)=3) ↔ d≤i ∧ q<r) ∧
        ((d≤i ∧ W g (i-d)=3) ↔ d≤i ∧ r<q ∧ q≤a+r) := by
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
    have x : X g i=3 ↔ i%J<a := by
      rw [G.bitX3,v.2.2.1,u.2.1];clear u v w;unfold J at *;omega
    have y : Y g i=3 ↔ a<i%J ∧ i%J≤a+r := by
      rw [G.bitY3,x,v.2.2.2,u.2.2.1,u.1];clear u v w x;unfold J at *;omega
    have z : Z g i=3 ↔ i%J<r := by
      rw [G.bitZ3,y,u.2.2.2,w.1,u.2.1];clear u v w x y;unfold J at *;omega
    refine ⟨x,y,z,?_⟩
    rw [G.bitW3,z,w.2.1,u.2.2.1];clear u v w x y z;unfold J at *;omega

theorem oneB (D : Mixed11 S g a r 1) (ra : r<a) (pr : 2≤r) : False := by
  let J := a+r+2
  have G := gameOf D
  have data (i) :
      (i%J=r → Y g i=4) ∧
      (a=r+1 → i%J=a+r+1 → W g i≠4) := by
    induction i using Nat.strongRecOn with
    | ind i ih =>
      have m := Nat.mod_le i J
      have back (d) (u : d≤i%J) : (i-d)%J=i%J-d := by
        have := Nat.mod_lt (i-d) (show 0<J by unfold J;omega)
        have := Nat.mod_lt i (show 0<J by unfold J;omega)
        have := Schedule.step (by omega : d<J) i;omega
      constructor
      · intro p
        have x := (oneBits D ra pr i).1.mpr (show i%J<a by omega)
        have f := oneBits D ra pr (i-1)
        have h := back 1 (by omega)
        have v := f.1.mpr (show (i-1)%J<a by omega)
        have z := f.2.2.1.mpr (show (i-1)%J<r by omega)
        have y : Y g i≠3 := fun e => (D.line _).2.2.2.2.1 (x.trans e.symm)
        have w (l : a≤i) : W g (i-a)≠4 := by
          have st := Schedule.step (by unfold J;omega : a<J) i
          have eq : (i-a)%J=2*r+2 := by unfold J at *;omega
          by_cases t : a=r+1
          · exact (ih (i-a) (by omega)).2 t (by omega)
          have hit := (oneBits D ra pr (i-a)).2.2.2.mpr
            (show r<(i-a)%J ∧ (i-a)%J≤a+r by omega)
          omega
        by_cases l : a≤i
        · have := w l;rw [G.bitY4];omega
        rw [G.bitY4];omega
      intro u f
      have late : Z g (i-1)=4 := by
        have e := back 1 (by omega);have h := back 2 (by omega)
        have z := oneBits D ra pr (i-1)
        have y := z.2.1.mpr (show a<(i-1)%J ∧ (i-1)%J≤a+r by omega)
        have w := oneBits D ra pr (i-2)
        have y' := w.2.1.mpr (show a<(i-2)%J ∧ (i-2)%J≤a+r by omega)
        have w' := w.2.2.2.mpr (show r<(i-2)%J ∧ (i-2)%J≤a+r by omega)
        have co := back (r+2) (by omega)
        have p := (ih (i-(r+2)) (by omega)).1 (by omega)
        have x : X g (i-1-r)≠4 := by
          intro b
          have w0 := (G.bitX4 _).mp b
          rw [show i-1-r-1=i-(r+2) by omega] at w0;omega
        have n : Z g (i-1)≠3 := fun h => (D.line _).2.2.2.2.2.1 (y.trans h.symm)
        rw [G.bitZ4,show i-1-1=i-2 by omega];omega
      exact fun f => (D.right D.sv (i:=i-1) (j:=i) (by omega)).2.2 (late.trans f.symm)
  obtain ⟨n,large,e,pu⟩ := copy D J (by unfold J;omega) J
  have y : Y g (1-1)=4 := (before D.toBoard D.ha (by omega)).2.1
  have z := previous D pu (by decide : 0<1) (by omega) (by omega) (by unfold J at *;omega) y
  have ph : (n-1-a-1)%J=r := by
    rw [Nat.sub_sub,Nat.sub_sub]
    have := Schedule.step (show 1+(a+1)<J by unfold J;omega) n
    unfold J at *;omega
  have k := (data (n-1-a-1)).1 ph
  exact (D.right D.sv (i:=n-1-a-1) (j:=n-1-a) (by unfold J at *;omega)).2.1 (k.trans z.symm)
end Dly
