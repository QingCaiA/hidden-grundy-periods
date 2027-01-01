import Parallel
namespace Dly
open PureGame PureGame.Rigidity Delay Seven ZSix
set_option maxHeartbeats 2400000
variable {S : Nat → Prop} {g : Nat → Nat} {a r b i j k m d n t h : Nat}

theorem noZero (D : Mixed11 S g a r b) (ra : r<a) (mod : b%(a+r+1)=0) : False := by
  let J := a+r+1
  have pr := D.hr;have pb := D.hb
  have G := gameOf D
  have aligned := alignedBits D ra (.inl mod)
  have m1 (i) (p : b≤i) : (i-b)%J=i%J := by
    have := Schedule.move (L:=a+r+1) (by omega) p
    have := Nat.mod_lt (i-b) (show 0<a+r+1 by omega)
    unfold J;omega
  have shift (i d) (pd : d<J) (li : d≤i) (f : d≤i%J) : (i-d)%J=i%J-d := by
    have := Nat.mod_lt (i-d) (show 0<J by omega)
    have := Schedule.step pd i
    omega
  have bits (i) :
      (0<i%J → i%J<a → Y g i=4) ∧
      (i%J=a+r → X g i=4 ∧ Y g i≠4 ∧ Z g i=4) := by
    induction i using Nat.strongRecOn with
    | ind i ih =>
      have xi := aligned i
      have mi := Nat.mod_le i J
      constructor
      · intro p l
        have x : X g i=3 := xi.1.mpr l
        have y : Y g i≠3 := fun h => (D.line i).2.2.2.2.1 (x.trans h.symm)
        have long (t : b≤i) : X g (i-b)=3 := (aligned _).1.mpr (by rw [m1 i t];exact l)
        have z : Z g (i-1)≠4 := by
          have e := shift i 1 (by unfold J;omega) (by omega) p
          by_cases h : (i-1)%J<r
          · have q := (aligned (i-1)).2.2.1.mpr h;omega
          have q := (ih (i-1) (by omega)).1 (by omega) (by omega)
          exact fun k => (D.line _).2.2.2.2.2.1 (q.trans k.symm)
        have w (t : a≤i) : W g (i-a)≠4 := by
          have e := Schedule.step (show a<J by unfold J;omega) i
          have f : r≤(i-a)%J ∧ (i-a)%J≤a+r := by unfold J at *;omega
          by_cases u : (i-a)%J<a+r
          · have q := (aligned (i-a)).2.2.2.mpr ⟨f.1,u⟩;omega
          have q := ((ih (i-a) (by omega)).2 (by omega)).2.2
          exact fun k => (D.line _).2.2.2.2.2.2 (q.trans k.symm)
        exact (G.bitY4 i).mpr ⟨y,by
          rintro (h|⟨t,h⟩|⟨_,h⟩|⟨t,h⟩)
          · omega
          · exact w t h
          · exact z h
          have := long t;omega⟩
      intro p
      have e (d) (l : d≤a+r) : (i-d)%J=a+r-d := by
        rw [shift i d (by unfold J;omega) (by omega) (by omega),p]
      have yz := (ih (i-a) (by omega)).1 (by rw [e _ (by omega)];omega)
        (by rw [e _ (by omega)];omega)
      have z : Z g (i-a)≠4 := fun k => (D.line _).2.2.2.2.2.1 (yz.trans k.symm)
      have prev := aligned (i-1)
      have y : Y g (i-1)=3 := prev.2.1.mpr (by change a≤(i-1)%J ∧ (i-1)%J<a+r;rw [e _ (by omega)];omega)
      have w : W g (i-1)=3 := prev.2.2.2.mpr (by change r≤(i-1)%J ∧ (i-1)%J<a+r;rw [e _ (by omega)];omega)
      have nx : X g i≠3 := fun f => by have t : i%J<a := xi.1.mp f;omega
      have x : X g i=4 := by rw [G.bitX4];omega
      have ny : Y g i≠4 := fun f => (D.line _).2.2.2.2.1 (x.trans f.symm)
      have co : Y g (i-r-1)=4 := by
        have v : (i-r-1)%J=a-1 := by rw [Nat.sub_sub,e _ (by omega)];omega
        exact (ih _ (by omega)).1 (by omega) (by omega)
      have xx : X g (i-r)≠4 := by
        intro f;have := (G.bitX4 _).mp f;omega
      have nz : Z g i≠3 := fun f => by have t : i%J<r := xi.2.2.1.mp f;omega
      refine ⟨x,ny,(G.bitZ4 i).mpr ⟨nz,?_⟩⟩
      rintro (f|⟨_,f⟩|⟨_,f⟩|⟨t,f⟩)
      · exact ny f
      · omega
      · exact xx f
      exact ((ih (i-b) (by omega)).2 ((m1 i t).trans p)).2.1 f
  obtain ⟨n,l,h,pu⟩ := copy D J (by unfold J;omega) (a+r+b)
  have f := (FifthMask.mark D (t:=n) (by omega) pu).2.2.2.1
  have e : (n-1)%J=a+r := by
    have := Schedule.step (show 1<J by unfold J;omega) n;unfold J at *;omega
  have := ((bits (n-1)).2 e).2.2
  omega
end Dly
