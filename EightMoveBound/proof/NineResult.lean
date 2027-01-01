import Transfer9
import NoParent9
import Classify

namespace Ninth
open PureGame PureGame.Rigidity Delay Oct
set_option maxHeartbeats 2200000

/-- This statement uses an upper bound m, not necessarily a member. -/
theorem pointwise {T : List Nat} {f : Nat → Nat} {m t : Nat}
    (hm : 8≤m) (len : T.length≤8) (pos : Positive (Delay.mem T))
    (sg : IsSG (Delay.mem T) f) (bd : ∀ r, Delay.mem T r → r≤m)
    (w : Pure (fun i => f i=0) 13) (u : Pure f t) (l : Least f t) : t≤3*m := by
  apply Nat.le_of_not_gt
  intro big
  have r := (Oct.reduce pos sg bd w u l len (by omega)).2
  have no (a b) (e : Aligned8.rule (Delay.mem T) a b) : False := by
    have := (Aligned8.linear e sg l bd).2;omega
  rcases ZSix.narrow pos sg w u l bd (by omega) r no with e|e|e
  · exact FirstMask.noOne e
  · exact Residual.noTwo e
  exact Cls.eastEmpty (Dly.restrict.mp (FifthMask.cut e bd big l))

theorem upper : EightLimit :=
  fun _ _ _ _ hm => pointwise (by omega)

theorem strict {T : List Nat} {f : Nat → Nat} {m t : Nat}
    (hm : 8≤m) (actual : m∈T) (len : T.length≤8) (pos : Positive (Delay.mem T))
    (sg : IsSG (Delay.mem T) f) (bd : ∀ r, Delay.mem T r → r≤m)
    (w : Pure (fun i => f i=0) 13) (u : Pure f t) (l : Least f t) : t+1≤3*m := by
  have ub := pointwise hm len pos sg bd w u l
  by_cases ne : t=3*m
  · have h : ¬Pure f 13 := fun r => by have := l.2 _ (asTail r);omega
    have pat : ∃ j, Pattern j (Delay.mem T) := by
      rcases (classify13 pos sg).mp ⟨w,h⟩ with ⟨a,b,_⟩|⟨a,b⟩
      · exact ⟨7,.inr ⟨rfl,a,b⟩⟩
      exact ⟨4,.inl ⟨rfl,a,b⟩⟩
    obtain ⟨j,a⟩ := pat
    have := (project a pos sg).modulus u
    rcases a with ⟨_,_,s⟩|⟨_,_,s⟩
    all_goals
      have k := s m actual
      simp only [List.mem_cons,List.not_mem_nil] at k
      omega
  omega

theorem attained (n : Nat) :
    let T := Aligned8.steps 1 (2*n+1)
    let m := 26*n+22
    T.Nodup ∧ T.length=8 ∧ m∈T ∧ (∀ s ∈ T, 0<s ∧ s≤m) ∧
    ∃ f, IsSG (Delay.mem T) f ∧ Losses f 7 ∧
      Pure (fun i => f i=0) 13 ∧ Least (fun i => f i=0) 13 ∧
      Pure f (3*m-1) ∧ Spec f (3*m-1) 0 := by
  have h := Aligned8.family (a:=1) (b:=2*n+1) (by decide) (by omega)
  dsimp only at h ⊢
  have r : Aligned8.exactPeriod 1 (2*n+1)=3*(26*n+22)-1 := by
    unfold Aligned8.exactPeriod
    split <;> omega
  rw [r,show 13*(1+(2*n+1))-4=26*n+22 by omega] at h
  obtain ⟨a,b,c,d,f,e,_,v,x,y,z,_⟩ := h
  exact ⟨a,b,c,d,f,e,v,x,y,⟨z.1.1.1,fun i => z.2.1 i (by omega)⟩,z⟩

theorem exactNine (W : Nat → Prop) (c : Nat) :
    Delay.Hides W 9 c ↔
      0<c ∧ ((W=WordAt 4 ∧ Trials 4 c) ∨ (W=WordAt 7 ∧ Trials 7 c)) := by
  refine ⟨forward upper,?_⟩
  rintro ⟨hc,⟨rfl,t⟩|⟨rfl,t⟩⟩ <;> exact backward hc t

theorem target :
    (∃ W c, Delay.Hides W 9 c) ↔ ∃ c, 0<c ∧ (Trials 4 c ∨ Trials 7 c) := by
  constructor
  · rintro ⟨W,c,h⟩
    obtain ⟨hc,t⟩ := (exactNine W c).mp h
    exact ⟨c,hc,t.imp And.right And.right⟩
  rintro ⟨c,hc,h|h⟩ <;> exact ⟨_,c,backward hc h⟩

end Ninth
