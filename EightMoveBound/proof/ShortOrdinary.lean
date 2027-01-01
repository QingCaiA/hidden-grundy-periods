import OneStep
/- Rebased from SixCore, Fifth, FifthFront and FifthEnd.
   No initial cycle is carried by Game. The colour tests use the ordinary recurrence. -/
namespace Dly.Game
open PureGame PureGame.Rigidity Delay Seven ZSix
set_option maxHeartbeats 2600000
variable {S : Nat → Prop} {g : Nat → Nat} {a r b i j : Nat}
variable (D : Game S g a r b)
include D

theorem live {x y s} (ss : S s)
    (d : (x%13+s%13)%13=y%13) (same : g x=g y) :
    Live (x%13) ∧ Live (y%13) := by
  have key : ∀ u v : Fin 13, (v.val+13-u.val)%13 ∈ R7 →
      ∀ i ∈ P7 u.val, i ∈ P7 v.val → Live u.val ∧ Live v.val := by
    unfold Live
    decide +kernel
  have safe : s%13 ∉ [0,1,6,7,12] := by
    have := (D.tab s).mp ss;have pa := D.pa;simp [eleven] at this;simp;omega
  simp only [List.mem_cons,List.not_mem_nil] at safe
  apply key ⟨_,Nat.mod_lt x (by decide)⟩ ⟨_,Nat.mod_lt y (by decide)⟩ _ _ (D.info.1 x)
  · rw [same];exact D.info.1 y
  change (y%13+13-x%13)%13 ∈ R7
  simp [R7];omega

/-- The only edges to check are those crossing the right boundary between live columns. -/
theorem close {q : Nat} (hq : 0<q)
    (size : ∀ s, S s → s<13*q)
    (wall : ∀ i j c d s, i<q → j<q → Live c → Live d → S s →
      13*i+c+s=13*(j+q)+d → g (13*i+c)≠g (13*j+d)) :
    Pure g (13*q) := by
  have h : 0<13*q := by omega
  apply cyclic_pure D.pos D.sg h
  intro n s ss
  rw [← Nat.mod_add_mod n (13*q) s]
  let x := n%(13*q)
  change g x≠g ((x+s)%(13*q))
  have lt : x<13*q := Nat.mod_lt n h
  by_cases l : x+s<13*q
  · rw [Nat.mod_eq_of_lt l]
    exact along D.sg ss rfl
  have := size _ ss
  rw [Nat.mod_eq_sub_mod (show 13*q≤x+s by omega),Nat.mod_eq_of_lt (show x+s-13*q<13*q by omega)]
  intro eq
  let y := x+s-13*q
  obtain ⟨lx,ly⟩ := D.live (x:=x) (y:=y) ss (by unfold y;omega) eq
  apply wall (x/13) (y/13) (x%13) (y%13) s (by omega) (by unfold y;omega) lx ly ss
  · rw [Nat.div_add_mod,Nat.mul_add,Nat.add_right_comm (13*(y/13)),Nat.div_add_mod]
    unfold y;omega
  rwa [Nat.div_add_mod,Nat.div_add_mod]


theorem su : S (13*r+4) := (D.tab _).mpr (.inr (.inr (.inl rfl)))
theorem sv : S (13*b+2) := (D.tab _).mpr (.inr (.inr (.inr rfl)))
theorem short : S (13*1-2) := (D.tab _).mpr (.inl (by decide))
theorem sa : S (13*a-4) := (D.tab _).mpr (.inr (.inl rfl))

theorem aligned (e : b+1=a+r) : Pure g (13*(a+r)) := by
  have pa := D.pa;have pr := D.pr
  apply D.close (by omega)
  · intro s ss
    have h := (D.tab s).mp ss
    simp [eleven] at h;omega
  intro i j c d s hi hj lc ld ss eq
  unfold Live at lc ld
  rcases (D.tab s).mp ss with h|h|h|h
  · simp [eleven] at h
    exact Ne.symm (along D.sg D.sv (by omega))
  · exact Ne.symm (along D.sg D.su (by omega))
  · exact Ne.symm (along D.sg D.sa (by omega))
  exact Ne.symm (along D.sg D.short (by omega))

theorem pre {B} (C : Chart a r B) (ra : r<a) (i) (l : i<b) (l' : i<B) :
    (X g i=3 ↔ C.X3 i) ∧
    (Y g i=3 ↔ C.Y3 i) ∧
    (Z g i=3 ↔ C.Z3 i) ∧
    (W g i=3 ↔ C.W3 i) ∧
    (X g i=4 ↔ C.X4 i) ∧
    (Y g i=4 ↔ C.Y4 i) ∧
    (Z g i=4 ↔ C.Z4 i) ∧
    (W g i=4 ↔ C.W4 i) := by
  have pr := D.pr
  induction i using Nat.strongRecOn with
  | ind i ih =>
    have sX3a : (a≤i ∧ Z g (i-a)=3) ↔ a≤i ∧ C.Z3 (i-a) := by
      by_cases l₀ : a≤i
      · simp only [(ih (i-a) (by omega) (by omega) (by omega)).2.2.1]
      simp [l₀]
    have sX31 : (1≤i ∧ Y g (i-1)=3) ↔ 1≤i ∧ C.Y3 (i-1) := by
      by_cases l₀ : 1≤i
      · simp only [(ih (i-1) (by omega) (by omega) (by omega)).2.1]
      simp [l₀]
    have hX3 : X g i=3 ↔ C.X3 i := by
      rw [D.bitX3,sX3a,sX31]
      have k := C.stepX3 pr ra i
      exact k.symm
    have sY3a : (a≤i ∧ W g (i-a)=3) ↔ a≤i ∧ C.W3 (i-a) := by
      by_cases l₀ : a≤i
      · simp only [(ih (i-a) (by omega) (by omega) (by omega)).2.2.2.1]
      simp [l₀]
    have sY31 : (1≤i ∧ Z g (i-1)=3) ↔ 1≤i ∧ C.Z3 (i-1) := by
      by_cases l₀ : 1≤i
      · simp only [(ih (i-1) (by omega) (by omega) (by omega)).2.2.1]
      simp [l₀]
    have hY3 : Y g i=3 ↔ C.Y3 i := by
      rw [D.bitY3,hX3,sY3a,sY31]
      simp only [Nat.not_le.mpr l,false_and,or_false]
      have k := C.stepY3 pr ra i
      exact k.symm
    have sZ31 : (1≤i ∧ W g (i-1)=3) ↔ 1≤i ∧ C.W3 (i-1) := by
      by_cases l₀ : 1≤i
      · simp only [(ih (i-1) (by omega) (by omega) (by omega)).2.2.2.1]
      simp [l₀]
    have sZ3r : (r≤i ∧ X g (i-r)=3) ↔ r≤i ∧ C.X3 (i-r) := by
      by_cases l₀ : r≤i
      · simp only [(ih (i-r) (by omega) (by omega) (by omega)).1]
      simp [l₀]
    have hZ3 : Z g i=3 ↔ C.Z3 i := by
      rw [D.bitZ3,hY3,sZ31,sZ3r]
      simp only [Nat.not_le.mpr l,false_and,or_false]
      have k := C.stepZ3 pr ra i
      simp only [Nat.not_le.mpr l',false_and,or_false] at k
      exact k.symm
    have sW3r : (r≤i ∧ Y g (i-r)=3) ↔ r≤i ∧ C.Y3 (i-r) := by
      by_cases l₀ : r≤i
      · simp only [(ih (i-r) (by omega) (by omega) (by omega)).2.1]
      simp [l₀]
    have hW3 : W g i=3 ↔ C.W3 i := by
      rw [D.bitW3,hZ3,sW3r]
      simp only [Nat.not_le.mpr l,false_and,or_false]
      have k := C.stepW3 pr ra i
      simp only [Nat.not_le.mpr l',false_and,or_false] at k
      exact k.symm
    have sX4a : (a≤i ∧ Z g (i-a)=4) ↔ a≤i ∧ C.Z4 (i-a) := by
      by_cases l₀ : a≤i
      · simp only [(ih (i-a) (by omega) (by omega) (by omega)).2.2.2.2.2.2.1]
      simp [l₀]
    have sX41 : (1≤i ∧ Y g (i-1)=4) ↔ 1≤i ∧ C.Y4 (i-1) := by
      by_cases l₀ : 1≤i
      · simp only [(ih (i-1) (by omega) (by omega) (by omega)).2.2.2.2.2.1]
      simp [l₀]
    have hX4 : X g i=4 ↔ C.X4 i := by
      rw [D.bitX4,Ne,hX3,sX4a,sX41]
      have k := C.stepX4 pr ra i
      exact k.symm
    have sY4a : (a≤i ∧ W g (i-a)=4) ↔ a≤i ∧ C.W4 (i-a) := by
      by_cases l₀ : a≤i
      · simp only [(ih (i-a) (by omega) (by omega) (by omega)).2.2.2.2.2.2.2]
      simp [l₀]
    have sY41 : (1≤i ∧ Z g (i-1)=4) ↔ 1≤i ∧ C.Z4 (i-1) := by
      by_cases l₀ : 1≤i
      · simp only [(ih (i-1) (by omega) (by omega) (by omega)).2.2.2.2.2.2.1]
      simp [l₀]
    have hY4 : Y g i=4 ↔ C.Y4 i := by
      rw [D.bitY4,Ne,hY3,hX4,sY4a,sY41]
      simp only [Nat.not_le.mpr l,false_and,or_false]
      have k := C.stepY4 pr ra i
      exact k.symm
    have sZ41 : (1≤i ∧ W g (i-1)=4) ↔ 1≤i ∧ C.W4 (i-1) := by
      by_cases l₀ : 1≤i
      · simp only [(ih (i-1) (by omega) (by omega) (by omega)).2.2.2.2.2.2.2]
      simp [l₀]
    have sZ4r : (r≤i ∧ X g (i-r)=4) ↔ r≤i ∧ C.X4 (i-r) := by
      by_cases l₀ : r≤i
      · simp only [(ih (i-r) (by omega) (by omega) (by omega)).2.2.2.2.1]
      simp [l₀]
    have hZ4 : Z g i=4 ↔ C.Z4 i := by
      rw [D.bitZ4,Ne,hZ3,hY4,sZ41,sZ4r]
      simp only [Nat.not_le.mpr l,false_and,or_false]
      have k := C.stepZ4 pr ra i
      simp only [Nat.not_le.mpr l',false_and,or_false] at k
      exact k.symm
    have sW4r : (r≤i ∧ Y g (i-r)=4) ↔ r≤i ∧ C.Y4 (i-r) := by
      by_cases l₀ : r≤i
      · simp only [(ih (i-r) (by omega) (by omega) (by omega)).2.2.2.2.2.1]
      simp [l₀]
    have hW4 : W g i=4 ↔ C.W4 i := by
      rw [D.bitW4,Ne,hW3,hZ4,sW4r]
      simp only [Nat.not_le.mpr l,false_and,or_false]
      have k := C.stepW4 pr ra i
      simp only [Nat.not_le.mpr l',false_and,or_false] at k
      exact k.symm
    exact ⟨hX3,hY3,hZ3,hW3,hX4,hY4,hZ4,hW4⟩

theorem bitsBefore (ra : r<a) (hi : i<b) :
    let m := i%(a+r+1)
    (X g i=3 ↔ m<a) ∧ (Y g i=3 ↔ a≤m ∧ m<a+r) ∧
    (Z g i=3 ↔ m<r) ∧ (W g i=3 ↔ r≤m ∧ m<a+r) ∧
    (Y g i=4 ↔ m<a ∧ (0<m ∨ i=0)) ∧ (W g i=4 ↔ m<r) := by
  let B := r+(a+r+1)*(b+1)
  have pr := D.pr
  have u := Nat.le_mul_of_pos_left (b+1) (show 0<a+r+1 by omega)
  have rb : r<B := by unfold B;omega
  have mod : B%(a+r+1)=r := by
    unfold B
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega : r<a+r+1)]
  let C := regular pr ra rb (.inr mod)
  obtain ⟨x,y,z,w,_,h,_,t⟩ := D.pre C ra i hi (by unfold B;omega)
  exact ⟨x,y,z,w,h,t⟩

theorem shortPure (ra : r<a) (mod : b%(a+r+1)=a+r-1) : Pure g (13*(b+1)) := by
  have pr := D.pr
  have lt : a≤b := by have := Nat.mod_le b (a+r+1);omega
  have m (d) (ld : d≤a) : (b-d)%(a+r+1)=a+r-1-d := by
    have t := Schedule.step (show d<a+r+1 by omega) b
    have := Nat.mod_lt (b-d) (show 0<a+r+1 by omega)
    omega
  have y : Y g (b-r)=4 := by
    apply (D.bitsBefore ra (i:=b-r) (by omega)).2.2.2.2.1.mpr
    rw [m r (by omega)]
    omega
  have w : W g (b-1)=3 := by
    apply (D.bitsBefore ra (i:=b-1) (by omega)).2.2.2.1.mpr
    rw [m 1 (by omega)]
    omega
  have z := D.bitsBefore ra (i:=b-a) (by omega)
  dsimp only at z
  rw [m a (by omega)] at z
  have t := D.bitX3 b
  have u := D.bitW4 b
  have v := D.bitZ3 b
  have l := D.bitY4 b
  have last : X g b≠3 ∧ Y g b≠4 ∧ Z g b≠3 ∧ W g b≠4 := by
    have c := z.2.2.1.mpr (by omega)
    have f := z.2.2.2.2.2.mpr (by omega)
    exact ⟨fun o => (t.mp o) (.inl ⟨lt,c⟩),fun o => (l.mp o).2 (.inr (.inl ⟨lt,f⟩)),
      fun o => (v.mp o) (.inr (.inl ⟨by omega,w⟩)),fun o => (u.mp o).2 (.inr (.inl ⟨by omega,y⟩))⟩
  clear t u v l z y w
  apply D.close (by omega)
  · intro s ss
    have h := (D.tab s).mp ss
    simp [eleven] at h;omega
  intro i j c d s hi hj lc ld ss eq
  unfold Live at lc ld
  rcases (D.tab s).mp ss with h|h|h|h
  · simp [eleven] at h
    exact Ne.symm (along D.sg D.sv (by omega))
  · have ij : j<a ∧ b<i+a := by omega
    have sz : Z g i≠3 ∧ W g i≠4 := by
      by_cases n : i=b
      · rw [n];exact last.2.2
      have p := D.bitsBefore ra (i:=i) (by omega)
      dsimp only at p
      have q := m (b-i) (by omega)
      rw [Nat.sub_sub_self (by omega : i≤b)] at q
      omega
    have f : X g j=3 ∧ Y g j=4 := by
      have k := D.bitsBefore ra (i:=j) (by omega)
      dsimp only at k
      rw [Nat.mod_eq_of_lt (by omega : j<a+r+1)] at k
      omega
    have j' : c=10 ∧ d=6 ∨ c=12 ∧ d=8 := by omega
    rcases j' with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact fun o => sz.1 (o.trans f.1)
    exact fun o => sz.2 (o.trans f.2)
  · have ij : j<r ∧ b<i+r := by omega
    have xy : X g i≠3 ∧ Y g i≠4 := by
      by_cases n : i=b
      · rw [n];exact ⟨last.1,last.2.1⟩
      have p := D.bitsBefore ra (i:=i) (by omega)
      dsimp only at p
      have q := m (b-i) (by omega)
      rw [Nat.sub_sub_self (by omega : i≤b)] at q
      omega
    have f : True ∧ Z g j=3 ∧ W g j=4 := by
      have k := D.bitsBefore ra (i:=j) (by omega)
      dsimp only at k
      rw [Nat.mod_eq_of_lt (by omega : j<a+r+1)] at k
      exact ⟨trivial,by omega,by omega⟩
    have j' : c=6 ∧ d=10 ∨ c=8 ∧ d=12 := by omega
    rcases j' with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact fun l => xy.1 (l.trans f.2.1)
    exact fun l => xy.2 (l.trans f.2.2)
  exact Ne.symm (along D.sg D.short (by omega))


end Dly.Game
