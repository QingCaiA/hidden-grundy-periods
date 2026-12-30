import Spectrum
namespace Delay
open PureGame PureGame.Rigidity

def mem (A : List Nat) (s : Nat) : Prop := s ∈ A
def AtMostSix (S : Nat → Prop) :=
  ∃ A : List Nat, A.length ≤ 6 ∧ ∀ s, S s ↔ s ∈ A

theorem exhaust {S : Nat → Prop} (small : AtMostSix S) (F : List Nat) {s}
    (nd : F.Nodup) (len : F.length=5) (f : ∀ x ∈ F, S x) (sm : S s) (new : s ∉ F) :
    S=rule F s := by
  obtain ⟨A,h,w⟩ := small
  funext x
  apply propext
  constructor
  · intro sx
    by_cases e : x∈F ∨ x=s
    · exact e
    have t : (x::s::F).Nodup := by
      rw [List.nodup_cons,List.nodup_cons,List.mem_cons]
      exact ⟨fun i => e i.symm, new, nd⟩
    have u : x::s::F ⊆ A := by
      intro y hy
      apply (w y).mp
      simp only [List.mem_cons] at hy
      rcases hy with rfl|rfl|m
      · exact sx
      · exact sm
      · exact f y m
    have := t.length_le_of_subset u
    rw [List.length_cons,List.length_cons,len] at this
    omega
  rintro (m|rfl)
  · exact f _ m
  · exact sm

def Classification (S : Nat → Prop) (g : Nat → Nat) : Prop :=
  (Pure g 13 ∧ Spec g 13 0) ∨
  (g=fiveValue ∧ Spec g 13 6) ∨
  (∃ k, 2≤k ∧ S=other k ∧ g=Other.value k ∧ Spec g (13*k) 0) ∨
  (∃ k, 1≤k ∧ (S=rule ten (13*k+4) ∨ S=rule eleven (13*k+4)) ∧
    g=Stop10.g k ∧ Spec g 13 (13*k)) ∨
  (∃ k, 1≤k ∧ S=rule ten (13*k-4) ∧ g=Flip.g k ∧ Spec g (26*k) 0) ∨
  (∃ k, 1≤k ∧ S=rule eleven (13*k-4) ∧ g=Pulse.g k ∧ Spec g 13 (13*k+9))

theorem six {S g} (small : AtMostSix S) (hs : Positive S) (hg : IsSG S g)
    (hp : Pure (fun n => g n=0) 13) (l : Least (fun n => g n=0) 13) :
    Classification S g := by
  by_cases p : Pure g 13
  · exact .inl ⟨p,small_spec l (fun n _ => p.2 n) (by omega)⟩
  right
  rcases (classify13 hs hg).mp ⟨hp,p⟩ with ⟨⟨A,a,b⟩,_,s,ss,mod⟩|⟨a,b⟩
  · have t : (∀ x ∈ ten, S x) ∨ (∀ x ∈ eleven, S x) := by
      have sub : (∀ x ∈ ten, x<13 ∧ x∈A) ∨ (∀ x ∈ eleven, x<13 ∧ x∈A) :=
        (show ∀ A ∈ choices7, (∀ x ∈ ten, x<13 ∧ x∈A) ∨
          (∀ x ∈ eleven, x<13 ∧ x∈A) by decide +kernel) A a
      exact sub.imp (fun h x sm => (b x (h _ sm).1).mpr (h _ sm).2)
        (fun h x sm => (b x (h _ sm).1).mpr (h _ sm).2)
    have ne : s ≠ 4 := by
      rintro rfl
      exact (show ∀ A ∈ choices7, 4 ∉ A by decide +kernel) A a ((b 4 (by decide)).mp ss)
    have r : S=rule ten s ∨ S=rule eleven s := by
      rcases t with t|t
      · exact .inl (exhaust small ten (by decide) rfl t ss (by simp [ten];omega))
      exact .inr (exhaust small eleven (by decide) rfl t ss (by simp [eleven];omega))
    right; right
    rcases mod with m|m
    · left
      let k := s/13
      have hk : 0<k := by unfold k;omega
      have e : g=Stop10.g k := by
        apply unique hs hg
        rw [show s=13*(k+1)-9 by unfold k;omega] at r
        rcases r with r|r
        · rw [r];exact Stop10.mex hk
        · rw [r];exact Stop10.mex11 hk
      subst g
      rw [show s=13*k+4 by unfold k;omega] at r
      exact ⟨k,hk,r,rfl,Stop10.spec hk l⟩
    right
    let k := s/13+1
    have hk : 0<k := by unfold k;omega
    rw [show s=13*k-4 by unfold k;omega] at r
    rcases r with r|r
    · have e : g=Flip.g k := unique hs hg (by rw [r];exact Flip.mex hk)
      subst g
      exact .inl ⟨k,hk,r,rfl,Flip.spec hk⟩
    have e : g=Pulse.g k := unique hs hg (by rw [r];exact Pulse.mex hk)
    subst g
    exact .inr ⟨k,hk,r,rfl,Pulse.spec hk l⟩
  · have base := base4 a b
    by_cases e : ∃ s, S s ∧ s%13=7
    · obtain ⟨s,ss,mod⟩ := e
      have big : 13≤s := by
        by_cases low : s<13
        · have t := (a _ low).mp ss; simp [choice4] at t;omega
        omega
      let k := s/13+1
      have hk : 2≤k := by unfold k;omega
      have r : S=other k := by
        rw [exhaust small F4 (by decide) rfl base.1 ss (by simp [F4];omega)]
        funext x
        simp only [rule,F4,other,List.mem_cons,List.not_mem_nil]
        have eq : s=13*k-6 := by unfold k;omega
        grind
      have v : g=Other.value k := unique hs hg (by rw [r];exact Other.mex (by omega))
      subst g
      exact .inr (.inl ⟨k,hk,r,rfl,spec_zero (Other.periodic (by omega)) (Other.minimal (by omega))⟩)
    have v := unchanged4 hs hg base (fun s ss m => e ⟨s,ss,m⟩)
    subst g
    exact .inl ⟨rfl,five_spec l⟩

theorem six_bound {S g M} (c : Classification S g) (m : ∀ s, S s → s≤M) :
    ∃ p a, Spec g p a ∧ (p=13 ∨ p≤2*M+8) ∧ a≤M+13 := by
  rcases c with ⟨_,h⟩|⟨_,h⟩|⟨k,_,r,_,h⟩|⟨k,_,r,_,h⟩|⟨k,_,r,_,h⟩|⟨k,_,r,_,h⟩
  · exact ⟨_,_,h,.inl rfl,by omega⟩
  · exact ⟨_,_,h,.inl rfl,by omega⟩
  · have := m (13*k-6) (by rw [r];unfold other;omega)
    exact ⟨_,_,h,.inr (by omega),by omega⟩
  · have := m (13*k+4) (by rcases r with r|r <;> rw [r] <;> exact .inr rfl)
    exact ⟨_,_,h,.inl rfl,by omega⟩
  · have := m (13*k-4) (by rw [r];exact .inr rfl)
    exact ⟨_,_,h,.inr (by omega),by omega⟩
  · have := m (13*k-4) (by rw [r];exact .inr rfl)
    exact ⟨_,_,h,.inl rfl,by omega⟩

end Delay
