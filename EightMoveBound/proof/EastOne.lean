import West
namespace Dly
open PureGame PureGame.Rigidity Delay Seven ZSix
set_option maxHeartbeats 2400000
variable {S : Nat → Prop} {g : Nat → Nat} {a r b i j k m d n t h : Nat}

theorem eastBits (D : Mixed11 S g a r 1) (ar : a<r) (pa : 2≤a) (i) :
    let m := i%(a+r+2)
    (X g i=3 ↔ (m<r ∧ (a+r+2≤i ∨ m<a))) ∧ (Y g i=3 ↔ r<m ∧ m≤a+r) ∧
    (Z g i=3 ↔ m<r ∧ (i<a+r+2 ∨ r≤m+a)) ∧ (W g i=3 ↔ r<m ∨ (a+r+2≤i ∧ m+a+1<r)) := by
  have G := gameOf D
  let J := a+r+2
  induction i using Nat.strongRecOn with
  | ind i ih =>
    have one (d) (hd : 0<d) :
        let q := (i-d)%J
        ((d≤i ∧ X g (i-d)=3) ↔ d≤i ∧ (q<r ∧ (J≤i-d ∨ q<a))) ∧
        ((d≤i ∧ Y g (i-d)=3) ↔ d≤i ∧ r<q ∧ q≤a+r) ∧
        ((d≤i ∧ Z g (i-d)=3) ↔ d≤i ∧ q<r ∧ (i-d<J ∨ r≤q+a)) ∧
        ((d≤i ∧ W g (i-d)=3) ↔ d≤i ∧ (r<q ∨ (J≤i-d ∧ q+a+1<r))) := by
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
    have fst := Schedule.early (L:=J) (n:=i)
    have snd := Schedule.nextBlock (L:=J) (n:=i)
    have x : X g i=3 ↔ i%J<r ∧ (J≤i ∨ i%J<a) := by
      rw [G.bitX3,v.2.2.1,u.2.1];clear u v w;unfold J at *;omega
    have y : Y g i=3 ↔ r<i%J ∧ i%J≤a+r := by
      rw [G.bitY3,x,v.2.2.2,u.2.2.1,u.1];clear u v w x;unfold J at *;omega
    have z : Z g i=3 ↔ i%J<r ∧ (i<J ∨ r≤i%J+a) := by
      rw [G.bitZ3,y,u.2.2.2,w.1,u.2.1];clear u v w x y;unfold J at *;omega
    refine ⟨x,y,z,?_⟩
    rw [G.bitW3,z,w.2.1,u.2.2.1];clear u v w x y z;unfold J at *;omega

theorem eastOne (D : Mixed11 S g a r 1) (ar : a<r) (pa : 2≤a) : False := by
  obtain ⟨n,big,t,pu⟩ := copy D (a+r+2) (by omega) (a+r+2)
  have z := (eastBits D ar pa n).2.2.1
  have h := (D.head D.hr).2.1
  have eq : Z g n=3 := by
    unfold Z at *
    rw [Nat.add_comm,pu.2]
    simpa using h
  omega
end Dly
