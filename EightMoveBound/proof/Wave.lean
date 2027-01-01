import Bits
namespace Dly
open PureGame PureGame.Rigidity Delay Seven ZSix
set_option maxHeartbeats 2400000
variable {S : Nat → Prop} {g : Nat → Nat} {a r b i j k m d n t h : Nat}

namespace Train
variable {s u : Nat}
def span (a r h : Nat) := a+r+(if h=r then 1 else 0)
structure Block (g : Nat → Nat) (a r s h : Nat) : Prop where
  bound : h≤r
  xx : ∀ i, s≤i → i<s+span a r h → (X g i=3 ↔ i<s+a)
  yy : ∀ i, s≤i → i<s+span a r h → (Y g i=3 ↔ s+a≤i ∧ i<s+a+h)
  zz : ∀ i, s≤i → i<s+span a r h → (Z g i=3 ↔ i<s+r)
  stop : W g (s+span a r h-1)≠3

structure Rim (g : Nat → Nat) (a r s : Nat) : Prop where
  xx : ∀ i, i<s → s≤i+r → X g i≠3
  yy : 1≤s → Y g (s-1)≠3
  zz : ∀ i, i<s → s≤i+a → Z g i≠3
  ww : 1≤s → W g (s-1)≠3

theorem spanRange (a r h) : a+r≤span a r h ∧ span a r h≤a+r+1 :=
  by unfold span;split <;> omega

theorem rim (pr : 0<r) (ra : r<a) (f : Block g a r s h) :
    Rim g a r (s+span a r h) := by
  have l := spanRange a r h
  refine ⟨fun i p q => ?_,fun _ => ?_,fun i p q => ?_,fun _ => f.stop⟩
  · rw [Ne,f.xx _ (by omega) p];omega
  · rw [Ne,f.yy _ (by omega) (by omega)]
    have := f.bound;unfold span;split <;> omega
  rw [Ne,f.zz _ (by omega) p];omega

theorem borderZero : Rim g a r 0 :=
  ⟨by intros;omega,by intro;omega,by intros;omega,by intro;omega⟩

/-- The old block straddling the long look-back, and the first r rows of its successor. -/
structure Link (g : Nat → Nat) (a r b s t h : Nat) : Prop where
  bound : h≤r
  eq : s+a+h=t+b
  back : t=0 ∨ ∃ u j, Block g a r u j ∧ t=u+span a r j ∧ 2*r+span a r j≤a+h+(a+r)
  near : t=s ∨ (∀ i, t≤i → i<t+r → X g i=3 ∧ Z g i=3)

theorem forge (D : Mixed11 S g a r b) (ra : r<a)
    (p : Rim g a r s) (l : Link g a r b s t h) : Block g a r s h := by
  have pr := D.hr
  have pa := D.ha.1
  have eq := l.eq
  have hr := l.bound
  have G := gameOf D
  have xl (i) (lo : s≤i) (hi : i<s+a) : X g i=3 := by
    induction i using Nat.strongRecOn with
    | ind i ih =>
      apply (G.bitX3 i).mpr
      rintro (⟨d,z⟩|⟨d,y⟩)
      · exact p.zz _ (by omega) (by omega) z
      by_cases u : i=s
      · subst i;exact p.yy d y
      exact (D.line (i-1)).2.2.2.2.1 ((ih _ (by omega) (by omega) (by omega)).trans y.symm)
  have yl (i) (lo : s≤i) (hi : i<s+a) : Y g i≠3 :=
    fun f => (D.line i).2.2.2.2.1 ((xl i lo hi).trans f.symm)
  have first (i) (lo : s≤i) (hi : i<s+r) : Z g i=3 := by
    induction i using Nat.strongRecOn with
    | ind i ih =>
      apply (G.bitZ3 i).mpr
      rintro (y|⟨d,w⟩|⟨d,x⟩|⟨d,y⟩)
      · exact yl _ lo (by omega) y
      · by_cases e : i=s
        · subst i;exact p.ww d w
        exact (D.line (i-1)).2.2.2.2.2.2 ((ih _ (by omega) (by omega) (by omega)).trans w.symm)
      · exact p.xx _ (by omega) (by omega) x
      rcases l.back with z|⟨u,j,f,e,m⟩
      · omega
      have := spanRange a r j
      have v := (f.yy (i-b) (by omega) (by omega)).mp y
      omega
  have same (i) (lo : t≤i) (hi : i<t+r) : X g i=3 ∧ Z g i=3 := by
    rcases l.near with e|f
    · exact ⟨xl _ (by omega) (by omega),first _ (by omega) (by omega)⟩
    exact f _ lo hi
  have second (i) (lo : s+r≤i) (hi : i<s+a+r) : Z g i≠3 := by
    have x := xl (i-r) (by omega) (by omega)
    rw [Ne,G.bitZ3];omega
  have xr (i) (lo : s+a≤i) (hi : i<s+a+r) : X g i≠3 := by
    have z := first (i-a) (by omega) (by omega)
    rw [Ne,G.bitX3];omega
  have yr (i) (lo : s+a≤i) (hi : i<s+a+r) : Y g i=3 ↔ i<s+a+h := by
    have x := xr i lo hi
    have z := second (i-1) (by omega) (by omega)
    have w : W g (i-a)≠3 :=
      fun f => (D.line _).2.2.2.2.2.2 ((first (i-a) (by omega) (by omega)).trans f.symm)
    rw [G.bitY3]
    by_cases cut : i<s+a+h
    · have pre (d : b≤i) : X g (i-b)≠3 := by
        rcases l.back with z|⟨u,j,f,e,m⟩
        · omega
        have := spanRange a r j
        rw [Ne,f.xx _ (by omega) (by omega)];omega
      by_cases d : b≤i
      · have := pre d;omega
      omega
    have := (same (i-b) (by omega) (by omega)).1
    omega
  have tip (f : h=r) :
      X g (s+a+r)≠3 ∧ Y g (s+a+r)≠3 ∧ Z g (s+a+r)≠3 ∧ W g (s+a+r)≠3 := by
    have prev : Y g (s+a+r-1)=3 := (yr _ (by omega) (by omega)).mpr (by omega)
    have x : X g (s+a+r)≠3 := by rw [Ne,G.bitX3];omega
    have w (i) (lo : s+r≤i) (hi : i<s+a+r) : W g i=3 := by
      have z := second i lo hi
      have y := yl (i-r) (by omega) (by omega)
      have pre (d : b≤i) : Z g (i-b)≠3 := by
        rcases l.back with z|⟨u,j,e,n,m⟩
        · omega
        have := spanRange a r j
        rw [Ne,e.zz _ (by omega) (by omega)];omega
      rw [G.bitW3]
      by_cases d : b≤i
      · have := pre d;omega
      omega
    have mid := w (s+r) (by omega) (by omega)
    have last := w (s+a+r-1) (by omega) (by omega)
    have midY := (yr (s+a) (by omega) (by omega)).mpr (by omega)
    refine ⟨x,?_,?_,?_⟩
    · rw [Ne,G.bitY3,show s+a+r-a=s+r by omega];omega
    · rw [Ne,G.bitZ3];omega
    rw [Ne,G.bitW3,Nat.add_sub_cancel];omega
  have len := spanRange a r h
  have endpt (i) (lo : s+a+r≤i) (hi : i<s+span a r h) : i=s+a+r ∧ h=r := by
    unfold span at hi;split at hi <;> omega
  refine ⟨hr,fun i lo hi => ?_,fun i lo hi => ?_,fun i lo hi => ?_,?_⟩
  · by_cases cut : i<s+a+r
    · exact ⟨fun k => Nat.lt_of_not_ge (fun n => xr i n cut k),xl i lo⟩
    obtain ⟨rfl',f⟩ := endpt i (by omega) hi
    rw [rfl'];have := tip f;omega
  · by_cases cut : i<s+a+r
    · by_cases m : i<s+a
      · have := yl i lo m;omega
      have := yr i (by omega) cut;omega
    obtain ⟨e,f⟩ := endpt i (by omega) hi
    rw [e];have := tip f;omega
  · by_cases cut : i<s+a+r
    · exact ⟨fun k => Nat.lt_of_not_ge (fun n => second i n cut k),first i lo⟩
    obtain ⟨e,f⟩ := endpt i (by omega) hi
    rw [e];have := tip f;omega
  by_cases f : h=r
  · rw [show s+span a r h-1=s+a+r by simp [span,f,Nat.add_assoc];omega]
    exact (tip f).2.2.2
  have m : s+span a r h-1=s+a+r-1 := by simp [span,f,Nat.add_assoc]
  have z := (same (s+a+r-1-b) (by omega) (by omega)).2
  rw [m,Ne,G.bitW3];omega
end Train
end Dly
