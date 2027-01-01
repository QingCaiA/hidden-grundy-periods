import Projection9
namespace Ninth
open PureGame PureGame.Rigidity Delay Oct Seven
set_option maxHeartbeats 1800000

variable {j i K p q M : Nat} {S : Nat → Prop} {g f : Nat → Nat}

def Rejected (j : Nat) (S : Nat → Prop) (f : Nat → Nat) (q : Nat) :=
  ¬Clear S f q (Hot j) (Hot j) ∧
  (j=4 → ¬Clear S f q Xcol Zcol ∧ ¬Clear S f q Zcol Xcol)

/-- The function f is read only at live indices strictly below p. -/
def Certificate (j : Nat) (S : Nat → Prop) (f : Nat → Nat) (p : Nat) :=
  p%13=0 ∧ PrefixCells j S f p ∧ Clear S f p (Hot j) (Hot j) ∧
  ∀ q, 0<q → q%13=0 → q ∣ p → q<p → Rejected j S f q

theorem Model.toFour (D : Model 4 S g) (pu : Pure g p) : FourData S g := by
  rcases D.pat with ⟨_,h,t⟩|⟨h,_⟩
  · exact ⟨D.pos,D.sg,h,t,p,pu⟩
  omega

theorem Model.modulus (D : Model j S g) (pu : Pure g q) : q%13=0 := by
  have z : g (0+q)=0 := (pu.2 0).trans ((D.loss _).mpr (.inl (by decide)))
  have o : g (1+q)=0 := (pu.2 1).trans ((D.loss _).mpr (.inr (.inl (by decide))))
  rw [D.loss] at z o
  rcases D.pat with ⟨e,_⟩|⟨e,_⟩ <;> omega

theorem Model.reject (D : Model j S g) (pu : Pure g p) (lp : Least g p)
    (hq : 0<q) (m : q%13=0) (lt : q<p) : Rejected j S g q := by
  have ne : ¬Pure g q := fun h => Nat.not_le_of_lt lt (lp.2 q (asTail h))
  refine ⟨fun w => ne ((D.test hq m).mpr w),?_⟩
  rintro rfl
  have e := (D.toFour pu).eitherSide m hq
  exact ⟨fun w => ne (e.1.mpr w),fun w => ne (e.2.mpr w)⟩

theorem Model.cert (D : Model j S g) (pu : Pure g p) (lp : Least g p) :
    Certificate j S g p :=
  ⟨D.modulus pu,fun i _ h => D.cells i h,(D.test pu.1 (D.modulus pu)).mp pu,
    fun _ h m _ l => D.reject pu lp h m l⟩

theorem moveClear (bd : ∀ s, S s → s≤M) (lt : M<p)
    (small : q≤p) (agree : ∀ i, i<p → Hot j i → f i=g i)
    (c : Clear S f q (Hot j) (Hot j)) : Clear S g q (Hot j) (Hot j) := by
  intro i s x sm a b y
  have := bd s sm
  rw [←agree i (by omega) x,←agree _ (by omega) y]
  exact c i s x sm a b y

theorem Model.fromCert (D : Model j S g) (bd : ∀ s, S s → s≤M) (lt : M<p)
    (cert : Certificate j S f p) : Pure g p ∧ Spec g p 0 := by
  obtain ⟨m,cells,turn,short⟩ := cert
  have matchAt := D.recover cells
  have pp : 0<p := by omega
  have pu := (D.test pp m).mpr (moveClear bd lt (Nat.le_refl _) matchAt turn)
  have w : SGCert.Window g M 0 p := fun i _ _ => pu.2 i
  refine ⟨pu,(SGCert.certify D.pos D.sg bd pp pp w w ?_ (by omega)).1⟩
  intro q h d l a
  have t : Pure g q := ⟨h,fun i => (SGCert.window D.pos D.sg bd).mp a i (by omega)⟩
  have r := D.modulus t
  exact (short q h r d l).1 (moveClear bd lt (by omega : q≤p)
    (fun i k b => (matchAt i k b).symm) ((D.test h r).mp t))

theorem decode (pat : Pattern j S) (pos : Positive S) (bd : ∀ s, S s → s≤M)
    (lt : M<p) (cert : Certificate j S f p) :
    ∃ g, IsSG S g ∧ Losses g j ∧ Pure g p ∧ Spec g p 0 ∧
      (∀ n, Hot j n → g n=f (n%p)) ∧ (∀ n, ¬Hot j n → g n=low j n) ∧
      (∀ t N, (0<t ∧ From g t N) ↔ 0<t ∧ p ∣ t) := by
  obtain ⟨g,sg⟩ := Aligned8.sg_exists pos
  have D := project pat pos sg
  obtain ⟨pu,spec⟩ := D.fromCert bd lt cert
  refine ⟨g,sg,D.loss,pu,spec,?_,D.frozen,fun t N => ?_⟩
  · intro n h
    have u : (n%p)%13=n%13 := Nat.mod_mod_of_dvd n (Nat.dvd_of_mod_eq_zero cert.1)
    have a : Hot j (n%p) := by unfold Hot at *;rwa [u]
    exact (pure_mod pu n).symm.trans (D.recover cert.2.1 _ (Nat.mod_lt _ pu.1) a).symm
  simpa using exact_shifts spec t N

/-- Exclusive high-colour demand. Only forward moves actually available at i count. -/
def Private (j : Nat) (S : Nat → Prop) (f : Nat → Nat) (p s : Nat) :=
  ∃ i, i<p ∧ Hot j i ∧ s≤i ∧ Hot j (i-s) ∧ f (i-s)<f i ∧
    ∀ t, S t → t≤i → Hot j (i-t) → f (i-t)=f (i-s) → t=s

theorem shrink {T : Nat → Prop} {s : Nat}
    (orig : Pattern j S) (pat : Pattern j T) (pos : Positive S) (del : ∀ t, T t ↔ S t ∧ t≠s)
    (bd : ∀ t, S t → t≤M) (lt : M<p)
    (cert : Certificate j S f p) (no : ¬Private j S f p s) :
    ∃ g, IsSG T g ∧ Pure (fun i => g i=0) 13 ∧ Pure g p ∧ Least g p := by
  have pt : Positive T := fun t h => pos t ((del _).mp h).1
  have bt : ∀ t, T t → t≤M := fun t h => bd _ ((del _).mp h).1
  obtain ⟨g,sg⟩ := Aligned8.sg_exists pt
  have D := project pat pt sg
  obtain ⟨g',sg'⟩ := Aligned8.sg_exists pos
  have E := project orig pos sg'
  obtain ⟨pu',sp'⟩ := E.fromCert bd lt cert
  obtain ⟨m,h,c,_⟩ := cert
  have pref : PrefixCells j T f p := by
    intro i l a
    have y := h i l a
    refine ⟨y.1,fun t u k => y.2.1 t ((del _).mp u).1 k,?_⟩
    intro v hv w
    obtain ⟨t,b,k,x,e⟩ := y.2.2 v hv w
    by_cases z : t=s
    · subst t
      apply Classical.byContradiction
      intro bad
      refine no ⟨i,l,a,k,x,by omega,?_⟩
      intro u uS le hot eq
      exact Classical.byContradiction fun ne =>
        bad ⟨u,(del _).mpr ⟨uS,ne⟩,le,hot,eq.trans e⟩
    exact ⟨t,(del _).mpr ⟨b,z⟩,k,x,e⟩
  have safe : Clear T f p (Hot j) (Hot j) := fun i t x u => c i t x ((del _).mp u).1
  have agree := D.recover pref
  have pu := (D.test (by omega : 0<p) m).mpr (moveClear bt lt (Nat.le_refl _) agree safe)
  have e : g=g' := by
    funext i
    by_cases hi : Hot j (i%p)
    · exact (pure_mod pu i).symm.trans (((agree _ (Nat.mod_lt _ pu.1) hi).symm.trans
        (E.recover h _ (Nat.mod_lt _ pu.1) hi)).trans (pure_mod pu' i))
    exact (pure_mod pu i).symm.trans ((D.frozen _ hi).trans
      ((E.frozen _ hi).symm.trans (pure_mod pu' i)))
  exact ⟨g,sg,D.word.1,pu,by rw [e];exact sp'.1⟩

end Ninth
