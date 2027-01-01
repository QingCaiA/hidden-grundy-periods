import Bits
namespace Cls
namespace Square
open PureGame Delay Dly ZSix
set_option maxHeartbeats 1300000
variable {S : Nat → Prop} {g : Nat → Nat} {a r b i j s : Nat}

def Strip (g : Nat → Nat) (a s j : Nat) :=
  (j<a → X g (s+j)=3) ∧ (a<j → X g (s+j)≠3) ∧
  (Y g (s+j)=3 ↔ a<j ∧ j<2*a) ∧
  (0<j → j<a → Z g (s+j)=3) ∧ (a≤j → Z g (s+j)≠3) ∧
  (j<a → W g (s+j)≠3) ∧ (a≤j → j<2*a → W g (s+j)=3)

def Group (g : Nat → Nat) (a s : Nat) :=
  (∀ j, j≤2*a → Strip g a s j) ∧ W g s=4 ∧ Y g (s+a)≠4 ∧ X g (s+(a+1))=4

theorem block (D : Game S g a a b) (pa : 2≤a) (big : 2*a+1≤b)
    (dv : 2*a+1 ∣ b+1) (ds : 2*a+1 ∣ s) : Group g a s := by
  induction s using Nat.strongRecOn with
  | ind s ih =>
    have prev : s=0 ∨ ∃ p, s=p+(2*a+1) ∧ Group g a p := by
      by_cases z : s=0
      · exact .inl z
      have := Nat.le_of_dvd (by omega) ds
      exact .inr ⟨s-(2*a+1),by omega,ih _ (by omega) (Nat.dvd_sub ds (Nat.dvd_refl _))⟩
    have long (j) (l : j<2*a) (k : b≤s+j) : Strip g a (s-(b+1)) (j+1) := by
      have dv' := Nat.dvd_sub ds dv
      exact (ih _ (by omega) dv').1 _ (by omega)
    have addr (j) (l : j<2*a) (k : b≤s+j) : s+j-b=s-(b+1)+(j+1) := by
      by_cases h : b+1≤s
      · omega
      have := Nat.le_of_dvd (by omega) (Nat.dvd_sub dv ds)
      omega
    have prevA (j) (l : j<a) :
        ¬(a≤s+j ∧ Z g (s+j-a)=3) ∧ ¬(a≤s+j ∧ X g (s+j-a)=3) ∧
        (j=0 → 0<s → Y g (s+j-a)=3) := by
      rcases prev with rfl|⟨p,h,H⟩
      · omega
      obtain ⟨_,x,y,_,z,_,_⟩ := H.1 (a+1+j) (by omega)
      rw [show s+j-a=p+(a+1+j) by omega]
      omega
    have first : ¬(1≤s ∧ Y g (s-1)=3) := by
      rcases prev with rfl|⟨p,h,H⟩
      · omega
      have y := (H.1 (2*a) (Nat.le_refl _)).2.2.1
      rw [show s-1=p+2*a by omega];omega
    have strip (j) (l : j≤2*a) : Strip g a s j := by
      induction j using Nat.strongRecOn with
      | ind j I =>
        have lagA (k : a≤j) : Strip g a s (j-a) := I _ (by omega) (by omega)
        have lag1 (k : 1≤j) : Strip g a s (j-1) := I _ (by omega) (by omega)
        have x : (j<a → X g (s+j)=3) ∧ (a<j → X g (s+j)≠3) := by
          rw [Ne,Dly.Game.bitX3 D]
          constructor
          · intro k
            have z := (prevA j k).1
            by_cases f : j=0
            · subst j;simpa using And.intro z first
            have y := (lag1 (by omega)).2.2.1
            rw [show s+j-1=s+(j-1) by omega];omega
          intro k
          by_cases m : j=2*a
          · have y := (lag1 (by omega)).2.2.1
            rw [show s+j-1=s+(j-1) by omega];omega
          have z := (lagA (by omega)).2.2.2.1
          rw [show s+j-a=s+(j-a) by omega];omega
        have y : Y g (s+j)=3 ↔ a<j ∧ j<2*a := by
          rw [Dly.Game.bitY3 D]
          by_cases k : j<a
          · omega
          have z := lag1 (by omega)
          obtain ⟨_,_,_,zl,zh,_,_⟩ := z
          obtain ⟨_,_,_,_,_,wl,wh⟩ := lagA (by omega)
          rw [show s+j-a=s+(j-a) by omega,show s+j-1=s+(j-1) by omega]
          by_cases t : j=2*a
          · omega
          have no : ¬(b≤s+j ∧ X g (s+j-b)=3) := by
            rintro ⟨k',u⟩
            rw [addr j (by omega) k'] at u
            exact (long j (by omega) k').2.1 (by omega) u
          omega
        have z : (0<j → j<a → Z g (s+j)=3) ∧ (a≤j → Z g (s+j)≠3) := by
          rw [Ne,Dly.Game.bitZ3 D]
          constructor
          · intro k f
            have zz := (prevA j f).2.1
            have w := (lag1 k).2.2.2.2.2.1
            have no : ¬(b≤s+j ∧ Y g (s+j-b)=3) := by
              rintro ⟨l',t⟩
              rw [addr j (by omega) l'] at t
              have := (long j (by omega) l').2.2.1
              omega
            rw [show s+j-1=s+(j-1) by omega];omega
          intro k
          have xx := (lagA k).1
          have ww := (lag1 (by omega)).2.2.2.2.2.2
          rw [show s+j-a=s+(j-a) by omega,show s+j-1=s+(j-1) by omega]
          omega
        refine ⟨x.1,x.2,y,z.1,z.2,?_,?_⟩
        · intro k
          rw [Ne,Dly.Game.bitW3 D]
          by_cases m : j=0
          · subst j
            rcases prev with rfl|⟨p,h,_⟩
            · have e := Dly.Game.bitZ3 D 0
              simp only [Nat.zero_add] at y ⊢;omega
            have e := (prevA 0 k).2.2 rfl (by omega);omega
          omega
        intro k f
        have yy := (lagA k).2.2.1
        have no : ¬(b≤s+j ∧ Z g (s+j-b)=3) := by
          rintro ⟨l',t⟩
          rw [addr j f l'] at t
          exact (long j f l').2.2.2.2.1 (by omega) t
        rw [Dly.Game.bitW3 D,show s+j-a=s+(j-a) by omega];omega
    have w : W g s=4 := by
      have w3 := (strip 0 (by omega)).2.2.2.2.2.1 (by omega)
      rw [Nat.add_zero] at w3
      have lz : b≤s → Z g (s-b)=3 := by
        intro h
        have e := addr 0 (by omega) (by omega)
        rw [Nat.add_zero] at e
        rw [e]
        exact (long 0 (by omega) (by omega)).2.2.2.1 (by decide) (by omega)
      rw [Dly.Game.bitW4 D]
      rcases prev with rfl|⟨p,h,H⟩
      · have z := Dly.Game.bitZ3 D 0
        have y := (strip 0 (by omega)).2.2.1
        simp only [Nat.zero_add] at y;omega
      have y := (prevA 0 (by omega)).2.2 rfl (by omega)
      have z := Dly.Game.bitZ4 D s
      have x := H.2.2.2
      rw [show p+(a+1)=s-a by omega] at x
      rw [Nat.add_zero] at y
      omega
    have y : Y g (s+a)≠4 := by
      rw [Ne,Dly.Game.bitY4 D,Nat.add_sub_cancel];omega
    have z := (strip 1 (by omega)).2.2.2.1 (by decide) (by omega)
    have x : X g (s+(a+1))=4 := by
      rw [Dly.Game.bitX4 D,Ne,Dly.Game.bitX3 D,show s+(a+1)-a=s+1 by omega,show s+(a+1)-1=s+a by omega]
      omega
    exact ⟨strip,w,y,x⟩
end Square
end Cls
