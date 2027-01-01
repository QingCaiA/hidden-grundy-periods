import Expand

namespace Seven
open PureGame PureGame.Rigidity Delay

/-- If the word repeats from zero, only moves smaller than the period
    are needed for the positive coverage conditions. -/
theorem drop {S T g p} (sg : IsSG S g) (hp : Pure g p)
    (sub : ∀ s, T s → S s) (keep : ∀ s, S s → s<p → T s) : IsSG T g := by
  intro n
  refine ⟨fun s st le => (sg n).1 _ (sub s st) le,?_⟩
  intro v hv
  have z := Nat.mod_lt n hp.1
  have u := Nat.mod_le n p
  rw [← pure_mod hp n] at hv
  obtain ⟨s,ss,le,e⟩ := (sg (n%p)).2 v hv
  refine ⟨s,keep s ss (by omega),by omega,?_⟩
  have m : (n-s)%p=n%p-s := by
    have : n-s=n%p-s+p*(n/p) := by have := Nat.mod_add_div n p;omega
    rw [this,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega : n%p-s<p)]
  rwa [← pure_mod hp (n-s),m]

def Mixed (S : Nat → Prop) (a b : Nat) :=
  ∀ s, S s ↔ s∈ten ∨ s=13*a-4 ∨ s=13*b+4

theorem mixedData {S a b} (ha : 0<a) (hb : 0<b) (mix : Mixed S a b) :
    Positive S ∧ Nine S a ∧ (∀ x ∈ ten, S x) ∧ Avoids S [0,1,6,7,12] ∧
    ∃ A ∈ choices7, Prefix S A := by
  refine ⟨?_,⟨ha,(mix _).mpr (.inr (.inl rfl)),?_⟩,
    fun x h => (mix x).mpr (.inl h),?_,?_⟩
  · intro s ss
    rw [mix] at ss
    simp [ten] at ss
    omega
  · intro s ss
    rw [mix] at ss
    simp [ten] at ss
    omega
  · intro s ss
    rw [mix] at ss
    simp [ten] at ss
    simp
    omega
  by_cases e : a=1
  · refine ⟨[10,9,8,5,3,2],by decide,?_⟩
    intro s h
    rw [mix]
    simp [ten]
    omega
  refine ⟨ten,by decide,?_⟩
  intro s h
  rw [mix]
  simp [ten]
  omega

theorem mixedPure {S g a b} (ha : 0<a) (hb : 0<b) (mix : Mixed S a b)
    (sg : IsSG S g) : Pure g (13*(a+b)) := by
  obtain ⟨hs,na,_,safe,A,ch,pr⟩ := mixedData ha hb mix
  have base := base7 ch pr safe
  have hw := word_of_prefix hs sg pr (verify7 A ch)
  have tab := palette (by decide) hs sg hw base.1 base.2 (test7 A ch)
  have cert : ∀ s ∈ ten, ∀ r : Fin 13, 13≤r.val+s →
      ∀ u ∈ P7 r.val, u ∉ P7 (r.val+s-13) := by decide +kernel
  let q := 13*(a+b)
  have pos : 0<q := by unfold q;omega
  have div : q%13=0 := by unfold q;omega
  have sum : 13*a-4+(13*b+4)=q := by unfold q;omega
  apply cyclic_pure hs sg pos
  intro n s ss
  rw [← Nat.mod_add_mod n q s]
  let x := n%q
  change g x≠g ((x+s)%q)
  have lt : x<q := Nat.mod_lt n pos
  by_cases early : x+s<q
  · rw [Nat.mod_eq_of_lt early]
    exact along sg ss rfl
  have short : s<q := by
    rw [mix] at ss
    simp [ten] at ss
    omega
  rw [Nat.mod_eq_sub_mod (show q≤x+s by omega),Nat.mod_eq_of_lt (show x+s-q<q by omega)]
  rcases (mix _).mp ss with sm|rfl|rfl
  · have u := tab x
    have v := tab (x+s-q)
    have small : s<13 := by simp [ten] at sm;omega
    have range : 13≤x%13+s := by omega
    rw [show (x+s-q)%13=x%13+s-13 by omega] at v
    intro eq
    rw [← eq] at v
    exact cert s sm ⟨x%13,by omega⟩ range _ u v
  · exact Ne.symm (along sg ((mix _).mpr (.inr (.inr rfl))) (by omega))
  exact Ne.symm (along sg na.2.1 (by omega))

/-- If the sum period shortens, the extra move is redundant. -/
theorem mixedExact {S g a b p} (ha : 0<a) (hb : 0<b) (mix : Mixed S a b)
    (sg : IsSG S g) (l : Least g p) :
    Pure g p ∧
    ((g=Flip.g a → p=26*a) ∧ (g≠Flip.g a → p=13*(a+b))) := by
  have q := mixedPure ha hb mix sg
  obtain ⟨u,N,h⟩ := l.1
  have pu : Pure g p := ⟨u,fun n => pull (show From g (13*(a+b)) 0 from fun i _ => q.2 i)
    q.1 (show From g p N from h) n (by omega)⟩
  refine ⟨pu,?_⟩
  constructor
  · intro e
    rw [e] at l
    have ll := (Flip.spec ha).1
    exact Nat.le_antisymm (l.2 _ ll.1) (ll.2 _ l.1)
  · intro ne
    by_cases k : p=13*(a+b)
    · exact k
    have two : 2*p≤13*(a+b) := by
      obtain ⟨d,e⟩ := divides l (asTail q)
      have dd : 2≤d := by
        by_cases z : d=0
        · rw [z,Nat.mul_zero] at e;omega
        by_cases w : d=1
        · rw [w,Nat.mul_one] at e;omega
        omega
      rw [e,Nat.mul_comm 2]
      exact Nat.mul_le_mul_left p dd
    obtain ⟨hs,na,sub,safe,A,ch,pr⟩ := mixedData ha hb mix
    by_cases f : p≤13*a-4
    · let T := rule ten (13*b+4)
      have inc (s) (ss : T s) : S s :=
        (mix s).mpr (ss.imp id Or.inr)
      have small : IsSG T g := by
        apply drop sg pu inc
        intro s ss le
        rcases (mix _).mp ss with t|e|e
        · exact .inl t
        · omega
        exact .inr e
      have old := makeBoard hs sg ch pr safe pu
      have B : Board T g := ⟨fun s ss => hs _ (inc s ss),small,.inl (by decide),
        fun s ss => safe _ (inc s ss),old.high,old.cycle⟩
      have first : g 10=3 := by rw [← (word_of_prefix hs sg pr (verify7 A ch)).2 10 (by decide)];rfl
      obtain ⟨s,ss,ms⟩ := B.needNine first ⟨13*b+4,.inr rfl,.inl (by omega)⟩
      simp [T,rule,ten] at ss
      omega
    have inc (s) (ss : rule ten (13*a-4) s) : S s := (mix s).mpr (ss.imp id Or.inl)
    have small : IsSG (rule ten (13*a-4)) g := by
      apply drop sg pu inc
      intro s ss le
      rcases (mix _).mp ss with t|e|e
      · exact .inl t
      · exact .inr e
      omega
    exact False.elim (ne (unique (fun s ss => hs _ (inc s ss)) small (Flip.mex ha)))

end Seven
