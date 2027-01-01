import Finite9
namespace Ninth
open PureGame PureGame.Rigidity Delay Oct Seven Height13
set_option maxHeartbeats 2300000

variable {j i K p q M : Nat} {S : Nat → Prop} {g f : Nat → Nat}

def FreeStep (j : Nat) (S : Nat → Prop) (s : Nat) :=
  13≤s ∨ (j=7 ∧ (s=9 ∨ s=10 ∧ S 11))

theorem changePattern {T : Nat → Prop} {s}
    (pat : Pattern j S) (a : FreeStep j S s) (del : ∀ t, T t ↔ S t ∧ t≠s) : Pattern j T := by
  have same (A) (h : Prefix S A) (b : 13≤s) : Prefix T A := by
    intro i l
    rw [del,h _ l]
    simp [show i≠s by omega]
  have safe (A) (h : Avoids S A) : Avoids T A := fun t m => h t ((del _).mp m).1
  rcases pat with ⟨rfl,pr,sf⟩|⟨rfl,⟨A,ch,pr⟩,sf⟩
  · exact .inl ⟨rfl,same _ pr (by unfold FreeStep at a;omega),safe _ sf⟩
  refine .inr ⟨rfl,?_,safe _ sf⟩
  rcases a with h|⟨_,e⟩
  · exact ⟨A,ch,same _ pr h⟩
  have sub : ∃ B ∈ choices7, ∀ t, t ∈ B ↔ t ∈ A ∧ t≠s := by
    have tab : ∀ A ∈ choices7, ∀ s ∈ [9,10], s ∈ A → (s=10 → 11 ∈ A) →
        ∃ B ∈ choices7, ∀ t : Fin 13, t.val ∈ B ↔ t.val ∈ A ∧ t.val≠s := by decide +kernel
    by_cases z : s ∈ A
    · have u := tab A ch s (by simp;omega) z (by
        intro k
        exact (pr _ (by decide)).mp (by rcases e with rfl|⟨_,m⟩;contradiction;exact m))
      obtain ⟨B,c,v⟩ := u
      refine ⟨B,c,fun t => ?_⟩
      by_cases l : t<13
      · exact v ⟨_,l⟩
      have sm : ∀ F ∈ choices7, ∀ i ∈ F, i<13 := by decide +kernel
      simp [show t∉A from fun w => l (sm _ ch t w),show t∉B from fun w => l (sm _ c t w)]
    refine ⟨A,ch,fun t => ⟨fun h => ⟨h,?_⟩,And.left⟩⟩
    exact fun eq => z (eq ▸ h)
  obtain ⟨B,c,v⟩ := sub
  exact ⟨B,c,fun t l => by rw [del,pr _ l,v]⟩

def Essential (j : Nat) (S : Nat → Prop) (g : Nat → Nat) (p : Nat) :=
  ∀ s, S s → FreeStep j S s → Private j S g p s

def Sparse4 (S : Nat → Prop) :=
  ∀ s, S s → s ∈ F4 ∨ 13≤s ∧ (s%13=6 ∨ s%13=7)

def Sparse7 (S : Nat → Prop) :=
  (S 10 ∨ S 11) ∧ ¬(S 10 ∧ S 11) ∧
  ∀ s, S s → s ∈ [2,3,5,8,10,11] ∨ Wing s ∨ s%13=9 ∨ s%13=11

theorem sparse4 (sf : Avoids S [0,1,3,4,9,10,12]) (pr : Prefix S choice4) (e : Essential 4 S g p) : Sparse4 S := by
  intro s sm
  by_cases h : s<13
  · exact .inl ((pr _ h).mp sm)
  obtain ⟨i,_,x,le,y,_⟩ := e s sm (.inl (by omega))
  simp [Hot] at x y
  have := sf _ sm
  simp only [List.mem_cons,List.not_mem_nil] at this
  exact .inr (by omega)

theorem sparse7 (pr : ∃ A ∈ choices7, Prefix S A)
    (sf : Avoids S [0,1,6,7,12]) (e : Essential 7 S g p) : Sparse7 S := by
  obtain ⟨A,c,h⟩ := pr
  have t := (show ∀ A ∈ choices7, 10 ∈ A ∨ 11 ∈ A by decide +kernel) A c
  have used (s) (sm : S s) (free : FreeStep 7 S s) :
      s%13=2 ∨ s%13=4 ∨ s%13=9 ∨ s%13=11 := by
    obtain ⟨i,_,x,le,y,_⟩ := e s sm free
    have := sf s sm
    simp only [List.mem_cons,List.not_mem_nil] at this
    simp [Hot,Live] at x y
    omega
  refine ⟨t.imp (h _ (by decide)).mpr (h _ (by decide)).mpr,?_,?_⟩
  · rintro ⟨m,n⟩
    have := used 10 m (.inr ⟨rfl,.inr ⟨rfl,n⟩⟩);omega
  intro s sm
  by_cases u : s<13
  · have b := (h _ u).mp sm
    have z := (show ∀ F ∈ choices7, ∀ t ∈ F, t∈[2,3,5,8,10,11] ∨ t=9 by decide +kernel) A c s b
    exact z.elim Or.inl (fun w => .inr (.inr (.inl (by omega))))
  have := used s sm (.inl (by omega))
  right;unfold Wing;omega

def Obstacle (S : Nat → Prop) (g : Nat → Nat) (d : Nat) :=
  (∀ u, BackLag S u → Z g (d+u)=2) ∧
    ∃ t u v w, ¬BackLag S t ∧ BackLag S u ∧ BackLag S v ∧ BackLag S w ∧
      v+w≤t ∧ t<u ∧ w≤d ∧ X g (d+t)=2 ∧ X g (d+t-u)=2 ∧ X g (t-v)=2 ∧
      (∀ j, d<j → j<d+t → X g j≠2)

def Filter4 (S : Nat → Prop) (g : Nat → Nat) (M : Nat) :=
  Sparse4 S ∧
  (∃ u v w, S u ∧ u%13=6 ∧ u≠6 ∧ S v ∧ v%13=7 ∧ S w ∧ w%13=7 ∧ w≠v) ∧
  (∀ d, FrontLag S d → (∀ r, FrontLag S r → r=0 ∨ r=d) → Obstacle S g d) ∧
  (∀ q, 0<q → q%13=0 → q≤2*M → ¬(Covered S q 6 ∨ Covered S q 7)) ∧
  (∀ q, 0<q → q%13=0 → q≤3*M → Rejected 4 S g q)

def Filter7 (S : Nat → Prop) (g : Nat → Nat) (M : Nat) :=
  Sparse7 S ∧
  (∃ a, Nine S a ∧
    (S 10 → (∃ u, S u ∧ Wing u) ∧ ∃ v, S v ∧ Back a v) ∧
    (S 11 → ¬Thin S ∧ ∃ u, S u ∧ u%13=4) ∧
    (Thin S → ∀ b, 0<b → S (13*b-2) → a<b)) ∧
  (∀ q, 0<q → q%13=0 → q≤2*M →
    ¬((Covered S q 9 ∧ Covered S q 11) ∨ (Covered S q 2 ∧ Covered S q 4))) ∧
  (∀ q, 0<q → q%13=0 → q≤3*M → Rejected 7 S g q)

theorem choose4 (D : Model 4 S g) (pu : Pure g p) (lp : Least g p)
    (bd : ∀ s, S s → s≤M) (hi : 13≤M) (big : 3*M<p) (e : Essential 4 S g p) :
    Filter4 S g M := by
  have F := D.toFour pu
  have ex := many4 D.pos D.sg F.pr F.safe bd lp (by omega) (by omega)
  refine ⟨sparse4 F.safe F.pr e,ex.2,fun d f u => F.gap f u bd lp (by omega),?_,?_⟩
  · intro q h m l side
    obtain ⟨r,N,t⟩ := lp.1
    have v := paired4 D.pos D.sg r (a:=N) t bd F.pr F.safe h m side
    have := lp.2 q ⟨h,N,v⟩;omega
  exact fun q h m l => D.reject pu lp h m (by omega)

theorem choose7 (D : Model 7 S g) (pu : Pure g p) (lp : Least g p)
    (bd : ∀ s, S s → s≤M) (hi : 13≤M) (big : 3*M<p) (e : Essential 7 S g p) :
    Filter7 S g M := by
  rcases D.pat with ⟨x,_⟩|⟨_,⟨A,c,pr⟩,sf⟩
  · omega
  have b := makeBoard D.pos D.sg c pr sf pu
  have hw := word_of_prefix D.pos D.sg pr (verify7 A c)
  have x : g 8=4 := by rw [← hw.2 8 (by decide)];rfl
  have y : g 10=3 := by rw [← hw.2 10 (by decide)];rfl
  have ne : ¬Pure g 13 := fun v => by have := lp.2 _ (asTail v);omega
  have z := (conflicts7 D.pos D.sg D.word.1 hw).mp ne
  obtain ⟨a,ha⟩ := pick (b.needNine y z)
  have v := ha.1
  have thin (h : Thin S) (r) (u : 0<r) (m : S (13*r-2)) : a<r :=
    Nat.lt_of_not_ge (fun l => forbidLeft b ha h (b:=r) (d:=r) (j:=0) m u u l rfl x y)
  refine ⟨sparse7 ⟨A,c,pr⟩ sf e,⟨a,ha,?_,?_,thin⟩,?_,?_⟩
  · intro t
    have sub (s) (sm : s∈ten) : S s := by
      have k := (show ∀ L ∈ choices7, 10 ∈ L → ∀ i ∈ ten, i<13 ∧ i∈L by decide +kernel)
        A c ((pr _ (by decide)).mp t) s sm
      exact (pr s k.1).mpr k.2
    exact Oct.both b ha c pr sub lp bd (by omega)
  · intro t
    refine ⟨fun h => by have := thin h 1 (by decide) t;omega,?_⟩
    apply Classical.byContradiction
    intro no
    exact earlyLeft b ha (b:=1) t (by decide) v (fun s sm r => no ⟨s,sm,r⟩)
  · intro q h m l side
    obtain ⟨r,N,t⟩ := lp.1
    have u := paired7 D.pos D.sg r (a:=N) t bd c pr sf h m side
    have := lp.2 q ⟨h,N,u⟩;omega
  exact fun q h m l => D.reject pu lp h m (by omega)
end Ninth
