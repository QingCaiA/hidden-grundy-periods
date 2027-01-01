import TwoCols
import AlignedFamily
namespace Ninth
open PureGame PureGame.Rigidity Delay Oct Seven
set_option maxHeartbeats 2500000

def Pattern (j : Nat) (S : Nat → Prop) :=
  (j=4 ∧ Prefix S choice4 ∧ Avoids S [0,1,3,4,9,10,12]) ∨
  (j=7 ∧ (∃ A ∈ choices7, Prefix S A) ∧ Avoids S [0,1,6,7,12])

def Hot (j n : Nat) := if j=4 then n%13=5 ∨ n%13=12 else Live (n%13)
def Hue (j v : Nat) := if j=4 then v=2 ∨ 4≤v else 3≤v
noncomputable def low (j n : Nat) := get (if j=4 then block4 else block7) (n%13)

def Cell (j : Nat) (S : Nat → Prop) (f : Nat → Nat) (i : Nat) :=
  Hue j (f i) ∧
  (∀ s, S s → s≤i → Hot j (i-s) → f (i-s)≠f i) ∧
  (∀ v, Hue j v → v<f i → ∃ s, S s ∧ s≤i ∧ Hot j (i-s) ∧ f (i-s)=v)

def PrefixCells (j : Nat) (S : Nat → Prop) (f : Nat → Nat) (n : Nat) :=
  ∀ i, i<n → Hot j i → Cell j S f i

structure Model (j : Nat) (S : Nat → Prop) (g : Nat → Nat) : Prop where
  pat : Pattern j S
  pos : Positive S
  sg : IsSG S g
  frozen : ∀ i, ¬Hot j i → g i=low j i
  cells : ∀ i, Hot j i → Cell j S g i
  loss : Losses g j

variable {j i K p q M : Nat} {S : Nat → Prop} {g f : Nat → Nat}

theorem hotAdd (j i : Nat) (m : q%13=0) : Hot j (i+q) ↔ Hot j i := by
  simp only [Hot,show (i+q)%13=i%13 by omega]

theorem project (pat : Pattern j S) (pos : Positive S) (sg : IsSG S g) : Model j S g := by
  rcases pat with ⟨rfl,pr,sf⟩|⟨rfl,⟨A,ch,pr⟩,sf⟩
  · have w := word_of_prefix pos sg pr verify4
    have b := base4 pr sf
    have h := palette (by decide) pos sg w b.1 b.2 test4
    have fixed (i) (no : ¬Hot 4 i) : g i=get block4 (i%13) := by
      have t := h i
      simp [Hot] at no
      simp [P4,no.1,no.2] at t
      have l : ∀ r : Fin 13, get block4 r.val<4 := by decide +kernel
      have := l ⟨i%13,by omega⟩
      change get block4 (i%13)<4 at this
      omega
    have win := (classify13 pos sg).mpr (.inr ⟨pr,sf⟩)
    refine ⟨.inl ⟨rfl,pr,sf⟩,pos,sg,fixed,?_,losses_of_word win.1 w (by decide +kernel)⟩
    intro n hn
    refine ⟨?_,fun s m l _ => (sg _).1 _ m l,?_⟩
    · have t := h n
      simp [Hot] at hn
      simp [P4,hn] at t
      simp [Hue];omega
    intro v hv lt
    obtain ⟨s,m,l,e⟩ := (sg n).2 v lt
    refine ⟨s,m,l,?_,e⟩
    apply Classical.byContradiction
    intro no
    rw [fixed _ no] at e
    have test : ∀ u : Fin 13, Hue 4 (get block4 u.val) →
        u.val=5 ∨ u.val=8 ∨ u.val=9 ∨ u.val=12 := by
      unfold Hue
      decide +kernel
    have alt : (n-s)%13=5 ∨ (n-s)%13=8 ∨ (n-s)%13=9 ∨ (n-s)%13=12 :=
      test ⟨_,by omega⟩ (e.symm ▸ hv)
    have := sf _ m
    simp only [List.mem_cons,List.not_mem_nil] at this
    simp [Hot] at hn no
    omega
  have w := word_of_prefix pos sg pr (verify7 A ch)
  have b := base7 ch pr sf
  have h := palette (by decide) pos sg w b.1 b.2 (test7 A ch)
  have fixed (i) (no : ¬Hot 7 i) : g i=get block7 (i%13) ∧ g i<3 := by
    have t := h i
    simp [Hot,Live] at no
    simp [P7,no.1,no.2.1,no.2.2.1,no.2.2.2] at t
    have l : ∀ r : Fin 13, ¬(r.val=6 ∨ r.val=8 ∨ r.val=10 ∨ r.val=12) →
        get block7 r.val<3 := by decide +kernel
    have k : get block7 (i%13)<3 := l ⟨i%13,by omega⟩ (by simp [no])
    omega
  have win := (avoids_iff pos sg w (by decide +kernel : ∀ i : Fin 13,
    safe 13 block7 i.val = true ↔ i.val ∉ [0,1,6,7,12])).mpr sf
  refine ⟨.inr ⟨rfl,⟨A,ch,pr⟩,sf⟩,pos,sg,fun i n => (fixed _ n).1,?_,
    losses_of_word win w (by decide +kernel)⟩
  intro n hn
  refine ⟨?_,fun s m l _ => (sg _).1 _ m l,?_⟩
  · have t := h n
    simp [Hot,Live] at hn
    simp [P7,hn] at t
    simp [Hue];omega
  intro v hv lt
  obtain ⟨s,m,l,e⟩ := (sg n).2 v lt
  refine ⟨s,m,l,?_,e⟩
  apply Classical.byContradiction
  intro no
  have := (fixed _ no).2
  simp [Hue] at hv
  omega

theorem Model.recover (D : Model j S g) (h : PrefixCells j S f K)
    (i : Nat) (l : i<K) (hot : Hot j i) : f i=g i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    have x := h i l hot
    have y := D.cells i hot
    rcases Nat.lt_trichotomy (f i) (g i) with lt|eq|lt
    · obtain ⟨s,m,b,c,e⟩ := y.2.2 _ x.1 lt
      have := D.pos s m
      exact False.elim (x.2.1 s m b c ((ih _ (by omega) (by omega) c).trans e))
    · exact eq
    obtain ⟨s,m,b,c,e⟩ := x.2.2 _ y.1 lt
    have := D.pos s m
    exact False.elim (y.2.1 s m b c ((ih _ (by omega) (by omega) c).symm.trans e))

theorem Model.word (D : Model j S g) :
    Pure (fun i => g i=0) 13 ∧ Least (fun i => g i=0) 13 := by
  have win : Pure (fun i => g i=0) 13 := ⟨by decide,fun i => propext (by
    change g (i+13)=0 ↔ g i=0
    rw [D.loss,D.loss];omega)⟩
  refine ⟨win,⟨win.1,0,fun n _ => win.2 n⟩,?_⟩
  rintro d ⟨hd,N,per⟩
  have z := (per (13*N) (by omega)).mpr ((D.loss _).mpr (.inl (by omega)))
  have o := (per (13*N+1) (by omega)).mpr ((D.loss _).mpr (.inr (.inl (by omega))))
  change g (13*N+d)=0 at z
  change g (13*N+1+d)=0 at o
  rw [D.loss] at z o
  rcases D.pat with ⟨e,_⟩|⟨e,_⟩ <;> omega

theorem Model.test (D : Model j S g) (hq : 0<q) (m : q%13=0) :
    Pure g q ↔ Clear S g q (Hot j) (Hot j) := by
  constructor
  · intro pu i s _ sm _ h _
    rw [←pu.2 i]
    exact (D.sg _).1 s sm h
  intro c
  refine ⟨hq,fun i => ?_⟩
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases hot : Hot j i
    · have x := D.cells i hot
      have y := D.cells (i+q) ((hotAdd _ _ m).mpr hot)
      rcases Nat.lt_trichotomy (g (i+q)) (g i) with lt|eq|lt
      · obtain ⟨s,sm,l,b,e⟩ := x.2.2 _ y.1 lt
        have := D.pos _ sm
        apply False.elim
        apply (D.sg _).1 s sm (by omega : s≤i+q)
        rw [show i+q-s=i-s+q by omega,ih _ (by omega),e]
      · exact eq
      obtain ⟨s,sm,l,b,e⟩ := y.2.2 _ x.1 lt
      by_cases sh : i<s
      · exact False.elim (c i s hot sm sh l b e)
      have := D.pos _ sm
      rw [show i+q-s=i-s+q by omega,ih _ (by omega)] at e
      exact False.elim ((D.sg i).1 s sm (by omega) e)
    rw [D.frozen _ hot,D.frozen _ (fun u => hot ((hotAdd _ _ m).mp u))]
    simp only [low,show (i+q)%13=i%13 by omega]

end Ninth
