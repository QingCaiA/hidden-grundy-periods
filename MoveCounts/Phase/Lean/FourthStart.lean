import PlusFour
namespace ZSix
open PureGame PureGame.Rigidity Delay Seven Oct
set_option maxHeartbeats 1600000
variable {S : Nat → Prop} {g : Nat → Nat} {a b r i j : Nat}

theorem contrast (pa : 0<a) (le : j≤i) (ne : phase a j≠phase a i) :
    ∃ k, k<i-j ∧ i-j≤k+a ∧ phase a k=3 := by
  induction j using Nat.strongRecOn generalizing i with
  | ind j ih =>
    by_cases e : j<a
    · have := start e
      have h : a≤i := Nat.le_of_not_lt fun z => ne (this.trans (start z).symm)
      refine ⟨i-a,by omega,by omega,?_⟩
      have s := swap pa (i-a)
      rw [Nat.sub_add_cancel h] at s
      have := bits a (i-a)
      omega
    have k := swap pa (j-a)
    have l := swap pa (i-a)
    rw [Nat.sub_add_cancel (by omega : a≤j)] at k
    rw [Nat.sub_add_cancel (by omega : a≤i)] at l
    obtain ⟨n,x,y,t⟩ := ih (j-a) (by omega) (i:=i-a) (by omega) (by omega)
    exact ⟨n,by omega,by omega,t⟩

theorem betweenBits (pa : 0<a) {x y z : Nat} (xy : x≤y) (yz : y≤z) (le : z≤x+a)
    (diff : phase a y≠phase a z) : phase a x=phase a y := by
  have t := Nat.div_le_div_right (c:=a) xy
  have u := Nat.div_le_div_right (c:=a) yz
  have v := Nat.div_le_div_right (c:=a) le
  rw [Nat.add_div_right _ pa] at v
  unfold phase at *
  split at diff <;> split at diff <;> split <;> omega

abbrev Fourth (S : Nat → Prop) (g : Nat → Nat) (a r b : Nat) :=
  Plus S g a r b (13*b-2)
namespace Plus
variable (D : Fourth S g a r b)
include D

theorem gap (hi : i<b) (low : b≤i+a) : Z g i≠3 := by
  intro z
  have x := D.startZ hi z
  have y := D.pair hi
  have hy : Y g i=4 := by omega
  exact forbidLeft D.toBoard D.ha D.small (b:=b) (j:=i) (d:=b-i) D.sv
    (by omega) (by omega) (by omega) (by omega) hy z

theorem xsrc (hi : 3<X g i) :
    (a≤i ∧ Z g (i-a)=3) ∨ (b≤i ∧ Y g (i-b)=3) := by
  obtain ⟨j,c,s,ss,l,e,z⟩ := D.reach (i:=i) (r:=6) (by decide) (Nat.le_refl 3) hi
  have := D.ha.1;have := D.hr;have := D.hb
  have u := (D.ps s).mp ss
  simp [ten] at u
  unfold Live at l
  have t : (c=10 ∧ j=i-a ∧ a≤i) ∨ (c=8 ∧ j=i-b ∧ b≤i) := by omega
  rcases t with ⟨rfl,rfl,h⟩|⟨rfl,rfl,h⟩
  · exact .inl ⟨h,z⟩
  exact .inr ⟨h,z⟩

theorem ysrc (hi : 4<Y g i) :
    X g i=4 ∨ (a≤i ∧ W g (i-a)=4) ∨ (b≤i ∧ Z g (i-b)=4) := by
  obtain ⟨j,c,s,ss,l,e,z⟩ := D.reach (i:=i) (r:=8) (by decide) (show 3≤4 by decide) hi
  have := D.ha.1;have := D.hr;have := D.hb
  have u := (D.ps s).mp ss
  simp [ten] at u
  unfold Live at l
  have t : (c=6 ∧ j=i) ∨ (c=12 ∧ j=i-a ∧ a≤i) ∨ (c=10 ∧ j=i-b ∧ b≤i) := by omega
  rcases t with ⟨rfl,rfl⟩|⟨rfl,rfl,h⟩|⟨rfl,rfl,h⟩
  · exact .inl z
  · exact .inr (.inl ⟨h,z⟩)
  exact .inr (.inr ⟨h,z⟩)

theorem extend (hi : i<b) :
    (Z g i=3 ∧ X g (i+a)=4 ∧ Y g (i+a)=3) ∨
    (Z g i≠3 ∧ X g (i+a)=3 ∧ Y g (i+a)=4) := by
  have ne := D.nine D.ha (i:=i) rfl
  have t := D.line (i+a)
  by_cases l : i+a<b
  · have f := D.pair l
    by_cases d : X g (i+a)=3
    · omega
    have k := D.firstX l (by omega)
    rw [Nat.add_sub_cancel] at k
    omega
  have n := D.gap hi (by omega)
  have start := before D.toBoard D.ha (i:=i+a-b) (by omega)
  change X g (i+a-b)=3 ∧ Y g (i+a-b)=4 ∧ Z g (i+a-b)≠4 at start
  have x : X g (i+a)=3 := by
    by_cases x : X g (i+a)=3
    · exact x
    have e := D.xsrc (i:=i+a) (by omega)
    rw [Nat.add_sub_cancel] at e
    omega
  have w := D.lastPair hi n
  by_cases y : Y g (i+a)≤4
  · omega
  have e := D.ysrc (i:=i+a) (by omega)
  rw [Nat.add_sub_cancel] at e
  omega

theorem earlyPhase (hi : i<b) (lt : i<r) : Z g i=phase a i := by
  have pa := D.ha.1
  induction i using Nat.strongRecOn with
  | ind i ih =>
    have t := D.line i
    have eq : X g i=phase a i := by
      by_cases l : i<a
      · rw [start l];exact (before D.toBoard D.ha l).1
      have s := swap pa (i-a)
      have k := D.extend (i:=i-a) (by omega)
      rw [Nat.sub_add_cancel (by omega : a≤i)] at s k
      have := ih (i-a) (by omega) (by omega) (by omega)
      have := bits a (i-a)
      omega
    have e := D.pair hi
    by_cases z : Z g i=3
    · have := D.startZ hi z;omega
    have := D.firstZ hi (Nat.le_refl 3) (by omega)
    by_cases z' : Z g i≤4
    · omega
    have := D.firstZ hi (k:=4) (by decide) (by omega)
    omega

theorem shiftB (le : b≤r) (k) : phase a (k+b)=phase a k := by
  by_cases h : phase a (k+b)=phase a k
  · exact h
  obtain ⟨l,lo,hi,hp⟩ := contrast D.ha.1 (show k≤k+b by omega) (Ne.symm h)
  exact False.elim (D.gap (i:=l) (by omega) (by omega)
    ((D.earlyPhase (i:=l) (by omega) (by omega)).trans hp))

theorem foldZ (hi : i+a+r<b) : Z g (i+a+r)=3 ↔ Z g i=3 := by
  have e := D.extend (i:=i) (by omega)
  have f := D.four D.su (i:=i+a) rfl
  constructor
  · intro h;omega
  intro h
  by_cases z : Z g (i+a+r)=3
  · exact z
  have := D.line (i+a+r)
  have src := D.firstZ hi (Nat.le_refl 3) (by omega)
  rw [Nat.add_sub_cancel] at src
  have ad := D.adjacent hi (by omega) (by have := D.line (i+a+r);omega)
  rw [Nat.add_sub_cancel] at ad
  omega

theorem modZ (hi : i<b) :
    Z g i=3 ↔ i%(a+r)<r ∧ phase a (i%(a+r))=3 := by
  have pa := D.ha.1
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases k : i<a+r
    · rw [Nat.mod_eq_of_lt k]
      by_cases l : i<r
      · rw [D.earlyPhase hi l];simp [l]
      have e := D.four D.su (i:=i-r) (j:=i) (by omega)
      have h : X g (i-r)=3 := (before D.toBoard D.ha (by omega)).1
      omega
    have f := D.foldZ (i:=i-(a+r)) (by omega)
    have eq : i-(a+r)+a+r=i := by omega
    rw [eq] at f
    have h := ih (i-(a+r)) (by omega) (by omega)
    apply f.trans
    apply h.trans
    have d : (i-(a+r))%(a+r)=i%(a+r) := by
      conv => rhs;arg 1;rw [← Nat.sub_add_cancel (show a+r≤i by omega)]
      rw [Nat.add_mod_right]
    simp only [d]
end Plus
end ZSix
