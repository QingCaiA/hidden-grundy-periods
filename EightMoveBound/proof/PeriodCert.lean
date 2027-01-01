import Spectrum
namespace SGCert
open PureGame Delay
set_option maxHeartbeats 1500000
variable {S : Nat → Prop} {g f : Nat → Nat} {a M p q : Nat}

/-- The wall rule at one position, including coverage. -/
def AtHeap (S : Nat → Prop) (f : Nat → Nat) (i : Nat) : Prop :=
  (∀ s, S s → s≤i → f (i-s) ≠ f i) ∧
    ∀ v, v < f i → ∃ s, S s ∧ s ≤ i ∧ f (i-s) = v

theorem agree {i j : Nat} (b : ∀ s, S s → s≤M) (u : M≤i) (v : M≤j)
    (fi : AtHeap S f i) (gj : AtHeap S g j)
    (eq : ∀ s, S s → f (i-s)=g (j-s)) : f i=g j := by
  rcases Nat.lt_trichotomy (f i) (g j) with h|h|h
  · obtain ⟨s,m,_,e⟩ := gj.2 _ h
    exact False.elim (fi.1 s m (Nat.le_trans (b s m) u) ((eq s m).trans e))
  · exact h
  obtain ⟨s,m,_,e⟩ := fi.2 _ h
  exact False.elim (gj.1 s m (Nat.le_trans (b s m) v) ((eq s m).symm.trans e))

/-- M successive matches suffice, irrespective of the size of q. -/
def Window (g : Nat → Nat) (M a q : Nat) :=
  ∀ i, a≤i → i<a+M → g (i+q)=g i

theorem window (pos : Positive S) (sg : IsSG S g) (b : ∀ s, S s → s≤M) :
    Window g M a q ↔ From g q a := by
  refine ⟨fun w i => ?_,fun h i l _ => h i l⟩
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro h
    by_cases t : i<a+M
    · exact w i h t
    apply agree b (by omega) (by omega) (sg (i+q)) (sg i)
    intro s sm
    have := pos _ sm;have := b _ sm
    rw [show i+q-s=i-s+q by omega]
    exact ih _ (by omega) (by omega)

/-- A periodic word checked on one full interior turn still has to
    pass the separate finite initial-state test. -/
theorem origin (pos : Positive S) (sg : IsSG S g) (b : ∀ s, S s → s≤M)
    (pu : Pure f q) (turn : ∀ i, M≤i → i<M+q → AtHeap S f i) :
    f=g ↔ ∀ i, i<M → f i=g i := by
  refine ⟨fun e i _ => congrFun e i,fun front => ?_⟩
  have late (i) (lo : M≤i) : AtHeap S f i := by
    induction i using Nat.strongRecOn with
    | ind i ih =>
      by_cases k : i<M+q
      · exact turn i lo k
      have pq := pu.1
      have p := ih (i-q) (by omega) (by omega)
      have val : f i=f (i-q) := by
        simpa only [Nat.sub_add_cancel (by omega : q≤i)] using pu.2 (i-q)
      have opt (s) (m : S s) : f (i-s)=f (i-q-s) := by
        have := b s m
        rw [← pu.2 (i-q-s),show i-q-s+q=i-s by omega]
      constructor
      · intro s m _
        have := b s m
        rw [opt s m,val]
        exact p.1 _ m (by omega)
      intro v h
      rw [val] at h
      obtain ⟨s,m,l,e⟩ := p.2 _ h
      exact ⟨s,m,by omega,(opt s m).trans e⟩
  funext i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases k : i<M
    · exact front i k
    apply agree b (by omega) (by omega) (late i (by omega)) (sg i)
    intro s m
    have := pos _ m;have := b _ m
    exact ih _ (by omega)

/-- It suffices to refute proper divisors of p.  The transfer from a
    usable shift q to the earliest start is valid even for q ≠ p. -/
theorem certify (pos : Positive S) (sg : IsSG S g) (b : ∀ s, S s → s≤M)
    (pq : 0<q) (pp : 0<p) (wq : Window g M a q) (wp : Window g M a p)
    (shorter : ∀ t, 0<t → t ∣ p → t<p → ¬ Window g M a t)
    (last : 0<a → g (a-1+q) ≠ g (a-1)) :
    Spec g p a ∧ p ∣ q ∧ ∀ t N, (0<t ∧ From g t N) ↔ 0<t ∧ p ∣ t ∧ a≤N := by
  have h := (window pos sg b).mp wp
  have k := (window pos sg b).mp wq
  have lp : Least g p := by
    have ex : ∃ t, Tail g t := ⟨p,pp,a,h⟩
    obtain ⟨t,w⟩ := ex
    have existsLeast : ∃ t, Least g t := by
      clear h k
      induction t using Nat.strongRecOn with
      | ind t ih =>
        by_cases ok : ∀ v, Tail g v → t≤v
        · exact ⟨t,w,ok⟩
        obtain ⟨v,e⟩ := Classical.not_forall.mp ok
        have e1 : Tail g v := Classical.byContradiction (fun n => e (fun r => False.elim (n r)))
        exact ih v (Nat.lt_of_not_ge (fun hn => e (fun _ => hn))) e1
    obtain ⟨m,l⟩ := existsLeast
    have hm := l.2 _ ⟨pp,a,h⟩
    have dv := divides l ⟨pp,a,h⟩
    obtain ⟨pm,N,w⟩ := l.1
    by_cases e : m=p
    · rwa [←e]
    exact False.elim (shorter m pm dv (by omega)
      ((window pos sg b).mpr (pull h pp (show From g m N from w))))
  have spec : Spec g p a := by
    refine ⟨lp,h,?_⟩
    intro ha fail
    have one : From g p (a-1) := by
      intro i hi
      by_cases l : i=a-1
      · rwa [l]
      exact h _ (by omega)
    exact last ha (pull one pp k (a-1) (by omega))
  exact ⟨spec,divides lp ⟨pq,a,k⟩,exact_shifts spec⟩
end SGCert
