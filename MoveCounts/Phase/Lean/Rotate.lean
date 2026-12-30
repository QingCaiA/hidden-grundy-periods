import Wings

/- Aligned pair of long lags in the Z7 eight-move problem.
   There is no assumption on the height or on the relation between a and b. -/
namespace Aligned8
open PureGame PureGame.Rigidity Delay Seven Oct
set_option maxHeartbeats 3000000
variable {S : Nat → Prop} {g : Nat → Nat} {a b p : Nat}

def rule (S : Nat → Prop) (a b : Nat) : Prop :=
  0<a ∧ 0<b ∧ Pieces S ten a (13*b+2) (13*(a+b)-4)

structure Frame (S : Nat → Prop) (g : Nat → Nat) : Prop where
  mex : IsSG S g
  high : ∀ n, 3 ≤ g n ↔ Live (n%13)

theorem liveStep (R : rule S a b) (B : Frame S g) {n k : Nat}
    (lo : 3 ≤ k) (lt : k < g n) :
    ∃ m s, m+s=n ∧ g m=k ∧
      ((n%13=6 ∧ (s=13*a-4 ∨ s=13*(a+b)-4)) ∨
       (n%13=8 ∧ (s=2 ∨ s=13*b+2 ∨ s=13*a-4 ∨ s=13*(a+b)-4)) ∨
       ((n%13=10 ∨ n%13=12) ∧ (s=2 ∨ s=13*b+2))) := by
  have lv := (B.high n).mp (by omega)
  obtain ⟨s,ss,bd,eq⟩ := (B.mex n).2 k lt
  have before := (B.high (n-s)).mp (by omega)
  have h := (R.2.2 s).mp ss
  have ha := R.1
  have hb := R.2.1
  simp [ten] at h
  unfold Live at lv before
  exact ⟨n-s,s,by omega,eq,by omega⟩

/-- The predecessor at displacement s is forbidden to have the value at n
    whenever the other displacement is an available step. -/
theorem compare (R : rule S a b) (B : Frame S g) {n q : Nat}
    (h : ((n%13=8 ∨ n%13=10) ∧ q=13*(a+b)-2) ∨ (n%13=6 ∧ q=13*b+4)) :
    g (n+q) ≤ g n := by
  apply Nat.le_of_not_gt
  intro bad
  have ha := R.1
  have hb := R.2.1
  have hi : 3≤g n := (B.high n).mpr (by unfold Live;omega)
  obtain ⟨m,s,sum,eq,poss⟩ := liveStep R B hi bad
  have multiple : n≤m := by omega
  have move : S (m-n) := (R.2.2 _).mpr (by simp [ten];omega)
  exact (along B.mex move (show n+(m-n)=m by omega)) eq.symm

theorem copy12 (R : rule S a b) (B : Frame S g) {n : Nat} (hn : n%13=12) :
    g (n+(13*a-6)) = g n := by
  have ha := R.1
  have hb := R.2.1
  have hi : 3≤g n := (B.high n).mpr (by unfold Live;omega)
  have hj : 3≤g (n+(13*a-6)) := (B.high _).mpr (by unfold Live;omega)
  apply Nat.le_antisymm
  · apply Nat.le_of_not_gt
    intro bad
    obtain ⟨m,s,sum,eq,poss⟩ := liveStep R B hi bad
    have move : S (n-m) := (R.2.2 _).mpr (by simp [ten];omega)
    exact (along B.mex move (show m+(n-m)=n by omega)) eq
  · apply Nat.le_of_not_gt
    intro bad
    obtain ⟨m,s,sum,eq,poss⟩ := liveStep R B hj bad
    have move : S (n+(13*a-6)-m) := (R.2.2 _).mpr (by simp [ten];omega)
    exact (along B.mex move (show m+(n+(13*a-6)-m)=n+(13*a-6) by omega)) eq

def turn (a b n : Nat) := if n%13=6 then 13*b+4 else 13*(a+b)-2
def primary (n : Nat) := n%13=6 ∨ n%13=8 ∨ n%13=10

/-- Rotate a primary heap forward. Every old high predecessor has an image,
    after replacing column 12 by its copy, which is still a legal predecessor. -/
theorem rotate (R : rule S a b) (B : Frame S g) (n : Nat)
    (h : primary n) : g (n+turn a b n)=g n := by
  have ha := R.1
  have hb := R.2.1
  induction n using Nat.strongRecOn with
  | ind n ih =>
    unfold primary at h
    apply Nat.le_antisymm
    · exact compare R B (by unfold turn;split <;> omega)
    apply Nat.le_of_not_gt
    intro lt
    let v := g (n+turn a b n)
    have hi : 3 ≤ v :=
      (B.high _).mpr (by unfold turn Live; split <;> omega)
    obtain ⟨m,s,sum,e,r⟩ := liveStep R B hi lt
    have prev : Live (m%13) := (B.high m).mp (by omega)
    have act : ∃ j, primary j ∧ j<n ∧ g j=v ∧
        ((n%13=6 ∧ j%13=10 ∧ (j+(13*a-4)=n ∨ j+(13*(a+b)-4)=n)) ∨
         (n%13=8 ∧ j%13=6 ∧ (j+2=n ∨ j+(13*b+2)=n)) ∨
         (n%13=10 ∧ j%13=8 ∧ (j+2=n ∨ j+(13*b+2)=n))) := by
      unfold Live at prev
      by_cases col : m%13=12
      · have c := copy12 R B col
        exact ⟨m+(13*a-6),by unfold primary;omega,by omega,c.trans e,by omega⟩
      exact ⟨m,by unfold primary;omega,by omega,e,by omega⟩
    obtain ⟨j,hj,ltj,eq,arc⟩ := act
    have image := (ih j ltj hj).trans eq
    let delta := n+turn a b n-(j+turn a b j)
    have move : S delta ∧ j+turn a b j+delta=n+turn a b n := by
      rw [R.2.2]
      simp only [ten,List.mem_cons,List.not_mem_nil]
      unfold delta turn
      split <;> split <;> omega
    exact (along B.mex move.1 move.2) image

theorem three (R : rule S a b) (B : Frame S g)
    (n : Nat) (n3 : n%13=6 ∨ n%13=8 ∨ n%13=10) :
    g (n+13*(2*a+3*b)) = g n := by
  have ha := R.1
  have hb := R.2.1
  let i := n+turn a b n
  let j := i+turn a b i
  have i3 : primary i := by unfold primary i turn;split <;> omega
  have j3 : primary j := by unfold primary j turn;unfold primary at i3;split <;> omega
  have z : j+turn a b j=n+13*(2*a+3*b) := by
    have u : i=n+turn a b n := rfl
    have w : j=i+turn a b i := rfl
    unfold turn at u w ⊢
    split at u <;> split at w <;> split <;> omega
  rw [← z,rotate R B j j3]
  change g (i+turn a b i)=g n
  rw [rotate R B i i3]
  exact rotate R B n n3

theorem basic {a b : Nat} (R : rule S a b) : Positive S ∧
    (∃ A ∈ choices7, Prefix S A) ∧ Avoids S [0,1,6,7,12] := by
  have ha := R.1
  have hb := R.2.1
  refine ⟨?_,?_,?_⟩
  · intro t st
    have h := (R.2.2 t).mp st
    simp [ten] at h
    omega
  · by_cases f : a=1
    · refine ⟨[10,9,8,5,3,2],by decide,fun t ht => ?_⟩
      rw [R.2.2 t]
      simp [ten]
      omega
    refine ⟨[10,8,5,3,2],by decide,fun t ht => ?_⟩
    rw [R.2.2 t]
    simp [ten]
    omega
  · intro t st
    have h := (R.2.2 t).mp st
    simp [ten] at h
    simp
    omega

theorem period (R : rule S a b) (sg : IsSG S g) :
    Pure g (13*(2*a+3*b)) := by
  obtain ⟨pos,⟨A,ch,pr⟩,sf⟩ := basic R
  have B : Frame S g := by
    refine ⟨sg,fun n => ?_⟩
    have ba := base7 ch pr sf
    have u := palette (by decide) pos sg (word_of_prefix pos sg pr (verify7 A ch))
      ba.1 ba.2 (test7 A ch) n
    by_cases h : Live (n%13)
    · unfold Live at h ⊢
      simp [P7,h] at u
      exact ⟨fun _ => h,fun _ => by omega⟩
    have max : ∀ t : Fin 13, ¬Live t.val → get block7 t.val < 3 := by
      unfold Live
      decide +kernel
    have small : get block7 (n%13) < 3 := max ⟨n%13, by omega⟩ h
    unfold Live at h ⊢
    simp [P7,h] at u
    exact ⟨fun _ => by omega,fun y => (h y).elim⟩
  have ha := R.1
  have hb := R.2.1
  refine ⟨by omega,fun n => ?_⟩
  by_cases h : n%13=6 ∨ n%13=8 ∨ n%13=10
  · exact three R B n h
  by_cases endcol : n%13=12
  · rw [←copy12 R B (n:=n+13*(2*a+3*b)) (by omega), ←copy12 R B endcol]
    rw [Nat.add_right_comm]
    exact three R B _ (by omega)
  have b7 := base7 ch pr sf
  have hw := word_of_prefix pos sg pr (verify7 A ch)
  have tab := palette (by decide) pos sg hw b7.1 b7.2 (test7 A ch)
  have low (m : Nat) (eq : m%13=n%13) : g m=get block7 (n%13) := by
    have z := (B.high m).mp
    have u : ¬Live (m%13) := by unfold Live; omega
    have l : g m≤4 := by
      have e : ¬3≤g m := fun t => u (z t)
      omega
    have e := tab m
    rw [Nat.min_eq_left l] at e
    unfold Live at u
    simp [P7,u] at e
    rwa [←eq]
  exact (low _ (by omega)).trans (low _ rfl).symm

theorem linear {M : Nat} (R : rule S a b) (sg : IsSG S g)
    (least : Least g p) (ub : ∀ s, S s → s ≤ M) :
    p ∣ 13*(2*a+3*b) ∧ p+1 ≤ 3*M := by
  have t := asTail (period R sg)
  have cap := least.2 _ t
  have ha := R.1
  have hb := R.2.1
  have bd := ub _ ((R.2.2 (13*(a+b)-4)).mpr (.inr (.inr (.inr rfl))))
  exact ⟨divides least t,by omega⟩

end Aligned8
