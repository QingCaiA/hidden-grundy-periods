import Bits
namespace Dly
open PureGame PureGame.Rigidity Delay Seven ZSix
set_option maxHeartbeats 2400000
variable {S : Nat → Prop} {g : Nat → Nat} {a r b i j k m d n t h : Nat}

theorem vanish (D : Mixed11 S g a r b) (ra : r<a)
    (rm : r≤b%(a+r+1)) (ma : b%(a+r+1)<a) : False := by
  let N := b-b%(a+r+1)
  let J := a+r+1
  have pr := D.hr
  have m := Nat.mod_le b J
  have eq : N+b%J=b := Nat.sub_add_cancel m
  have small : N+r≤b ∧ b<N+a := by unfold J at *;omega
  have cm : N%J=0 := by
    have h := Nat.mod_add_div b J
    rw [show N=J*(b/J) by omega,Nat.mul_mod_right]
  have back (i) (l : N≤i) (h : i<N+a) (p : a≤i) : Z g (i-a)≠3 := by
    have z := (D.bitsBefore ra (i:=i-a) (by omega)).2.2.1
    have f : (i-a)%J=i-N+r+1 := by
      have v : i%J=i-N := by
        rw [show i=N+(i-N) by omega,Nat.add_mod,cm,Nat.zero_add,Nat.mod_mod,
          Nat.mod_eq_of_lt (by unfold J;omega)]
        omega
      have u := Schedule.step (show a<J by unfold J;omega) i
      have w := Nat.mod_lt (i-a) (show 0<J by unfold J;omega)
      unfold J at *;omega
    unfold J at f;omega
  have prior (l : 1≤N) : Y g (N-1)≠3 := by
    have u := (D.bitsBefore ra (i:=N-1) (by omega)).2.1
    have z := Schedule.step (show 1<J by unfold J;omega) N
    unfold J at *;omega
  have G := gameOf D
  have xhead (i) (l : N≤i) (h : i<N+a) : X g i=3 := by
    induction i using Nat.strongRecOn with
    | ind i ih =>
      apply (G.bitX3 i).mpr
      rintro (⟨p,z⟩|⟨p,y⟩)
      · exact back i l h p z
      by_cases e : i=N
      · subst i;exact prior p y
      exact (D.line (i-1)).2.2.2.2.1 ((ih (i-1) (by omega) (by omega) (by omega)).trans y.symm)
  have front (i) (l : N≤i) (h : i<N+a+r) : Y g i≠3 := by
    by_cases u : i<N+a
    · exact fun y => (D.line i).2.2.2.2.1 ((xhead i l u).trans y.symm)
    have x : X g (i-b)=3 := (before D.toBoard D.ha (i:=i-b) (by omega)).1
    rw [Ne,G.bitY3];omega
  have stop (i) (l : N≤i) :
      Y g i≠3 ∧ (N+r≤i → Z g i≠3) := by
    induction i using Nat.strongRecOn with
    | ind i ih =>
      by_cases u : i<N+a+r
      · refine ⟨front i l u,fun t => ?_⟩
        have x := xhead (i-r) (by omega) (by omega)
        rw [Ne,G.bitZ3];omega
      have y := (ih (i-1) (by omega) (by omega)).1
      have z := (ih (i-a) (by omega) (by omega)).2 (by omega)
      have x : X g i=3 := by rw [G.bitX3];omega
      refine ⟨fun f => (D.line i).2.2.2.2.1 (x.trans f.symm),fun _ => ?_⟩
      by_cases d : N+a+r+r≤i
      · have y' := (ih (i-r-1) (by omega) (by omega)).1
        have z' := (ih (i-r-a) (by omega) (by omega)).2 (by omega)
        have x' : X g (i-r)=3 := by rw [G.bitX3];omega
        rw [Ne,G.bitZ3];omega
      have z' := (ih (i-1) (by omega) (by omega)).2 (by omega)
      have y' := (ih (i-1-r) (by omega) (by omega)).1
      have m0 : r≤i-1-b ∧ i-1-b<a+r+1 := by omega
      have hit : Z g (i-1-b)≠3 := by
        by_cases t : i-1-b<b
        · have o := (D.bitsBefore ra t).2.2.1
          rw [Nat.mod_eq_of_lt m0.2] at o;omega
        exact (ih (i-1-b) (by omega) (by omega)).2 (by omega)
      have w : W g (i-1)=3 := by rw [G.bitW3];omega
      rw [Ne,G.bitZ3];omega
  obtain ⟨n,big,_,pu⟩ := copy D 1 (by decide) (N+r)
  have f := (stop n (by omega)).2 (by omega)
  have h := (D.head pr).2.1
  unfold Z at f h
  rw [Nat.mul_zero,Nat.zero_add] at h
  rw [Nat.add_comm,pu.2] at f
  contradiction

theorem unitA (D : Mixed11 S g 1 r b) : b=r := by
  have pr := D.hr
  have pb := D.hb
  have G := gameOf D
  have noY (i) : Y g i≠3 := by
    induction i using Nat.strongRecOn with
    | ind i ih =>
      have v : 1≤i → Y g (i-1)≠3 := fun _ => ih _ (by omega)
      intro y
      have q := (G.bitY3 i).mp y
      have x := G.bitX3 i
      by_cases h : 1≤i
      · have := v h;omega
      omega
  have back (i) (p : r≤i) (z : Z g i=3) : r<i ∧ Z g (i-(r+1))=3 := by
    have x := G.bitX3 (i-r)
    have := noY (i-r-1)
    have := (G.bitZ3 i).mp z
    rw [←Nat.sub_sub];omega
  have prop (i) (z : Z g i=3) : i%(r+1)<r := by
    induction i using Nat.strongRecOn with
    | ind i ih =>
      by_cases lt : i<r
      · rw [Nat.mod_eq_of_lt (by omega)];omega
      obtain ⟨d,f⟩ := back i (by omega) z
      rw [Nat.mod_eq_sub_mod (by omega)]
      exact ih _ (by omega) f
  obtain ⟨n,big,c,pu⟩ := copy D (r+1) (by omega) (b+r+1)
  have head (i) (l : i<r) : Z g (n+i)=3 := by
    unfold Z;rw [Nat.mul_add,Nat.add_assoc,Nat.add_comm,pu.2];exact (D.head l).2.1
  have yes (i) (l : i≤n+r) (h : i%(r+1)<r) : Z g i=3 := by
    have descend (j) (p : i≤j) (q : i%(r+1)=j%(r+1)) (z : Z g j=3) : Z g i=3 := by
      induction j using Nat.strongRecOn with
      | ind j ih =>
        by_cases eq : i=j
        · rwa [eq]
        have d : r+1≤j := by
          by_cases u : j<r+1
          · rw [Nat.mod_eq_of_lt u,Nat.mod_eq_of_lt (by omega : i<r+1)] at q;omega
          omega
        have f := (back j (by omega) z).2
        rw [Nat.mod_eq_sub_mod d] at q
        apply ih _ (by omega) _ q f
        by_cases cut : i≤j-(r+1)
        · exact cut
        have a := Schedule.move (L:=r+1) (show 0<r+1 by omega)
          (i:=i) (d:=i-(j-(r+1))) (by omega)
        rw [Nat.sub_sub_self (by omega),Nat.mod_eq_of_lt (by omega : i-(j-(r+1))<r+1)] at a
        omega
    have top : i≤n+i%(r+1) := by
      by_cases t : i≤n
      · omega
      have q := Schedule.move (L:=r+1) (show 0<r+1 by omega) (i:=i) (d:=i-n) (by omega)
      rw [Nat.sub_sub_self (by omega),Nat.mod_eq_of_lt (by omega : i-n<r+1)] at q
      omega
    exact descend (n+i%(r+1)) top (by rw [Nat.add_mod n,c,Nat.zero_add,Nat.mod_mod,Nat.mod_mod]) (head _ h)
  have br : b≤r := by
    by_cases z : r<b
    · have zz := yes (r+1) (by omega) (by rw [Nat.mod_self];omega)
      have u := prop r
      have y := noY 0
      have t := G.bitW3 r
      rw [Nat.mod_eq_of_lt (by omega : r<r+1)] at u
      have v := (G.bitZ3 (r+1)).mp zz
      simp only [Nat.add_sub_cancel] at v
      rw [Nat.sub_self] at t;omega
    omega
  by_cases small : b<r
  · have y : Y g (b-b)=4 := (before D.toBoard D.ha (by omega)).2.1
    have z := previous D pu pb small (by omega) (by omega) y
    have e := Schedule.step (show b+1<r+1 by omega) n
    have v := yes (n-b-1) (by omega) (by rw [Nat.sub_sub];omega)
    omega
  omega
end Dly
