import SharpFamily
import SevenFour
import Growth

namespace Height13
open PureGame
set_option exponentiation.threshold 55000

/-- Fix the entire word and the three numerical budgets first. -/
def Feasible (W : Nat → Prop) (k H c : Nat) : Prop :=
  0<c ∧ Pure W 13 ∧ Least W 13 ∧
  ∀ N : Nat, ∃ (S : List Nat) (g : Nat → Nat) (M p : Nat),
    N≤M ∧ M ∈ S ∧ S.Nodup ∧ S.length=k ∧
    (∀ s ∈ S, 0<s ∧ s≤M) ∧ IsSG (PureExp.mem S) g ∧
    (fun i => g i=0)=W ∧ (∀ i, g i≤H) ∧ Pure g p ∧ Least g p ∧ 2^M ≤ p^c

theorem realize {W k H c} (hc : 0<c) (pw : Pure W 13) (lw : Least W 13)
    (all : ∀ N : Nat, ∃ S g i M p, N≤M ∧ Member W S g k H i M p c) : Feasible W k H c := by
  refine ⟨hc,pw,lw,?_⟩
  intro N
  obtain ⟨S,g,i,M,p,b,nd,len,m,bd,sg,_,z,cap,_,u,l,_,f⟩ := all N
  exact ⟨S,g,M,p,b,m,nd,len,bd,sg,z,cap,u,l,f⟩

theorem height_six_one : Feasible PureExp.profile 46 6 27456 := by
  apply realize (by decide) PureExp.pure_profile PureExp.profile_least
  intro N
  exact ⟨_,_,_,_,_,by omega,Solo.family (N+2) (by omega)⟩

theorem height_six_pair : Feasible PureExp.profile 77 6 22464 := by
  apply realize (by decide) PureExp.pure_profile PureExp.profile_least
  intro N
  exact ⟨_,_,_,_,_,by omega,Low.family (N+2) (by omega)⟩

theorem count_upper : Feasible PureExp.profile 43 7 17472 := by
  apply realize (by decide) PureExp.pure_profile PureExp.profile_least
  intro N
  exact ⟨_,_,_,_,_,by omega,Few.family (N+2) (by omega)⟩

theorem second_word : Feasible Four.profile 81 6 19968 := by
  apply realize (by decide) Four.pure_profile Four.profile_least
  intro N
  exact ⟨_,_,_,_,_,by omega,Four.family (N+2) (by omega)⟩

theorem height_five : Feasible Four.profile 85 5 52416 := by
  apply realize (by decide) Four.pure_profile Four.profile_least
  intro N
  exact ⟨_,_,_,_,_,by omega,Sharp.family (N+2) (by omega)⟩

theorem restrict {W k H c} (h : Feasible W k H c) :
    (W=PureExp.profile ∨ W=Four.profile) ∧ 7≤k ∧ 5≤H ∧ (W=Four.profile → 8≤k) := by
  obtain ⟨hc,pw,lw,ex⟩ := h
  obtain ⟨S,g,M,p,b,_,_,len,bd,sg,z,_,_,lp,f⟩ := ex (c*(4*c+8))
  have hs : Positive (PureExp.mem S) := fun s sm => (bd s sm).1
  have ub : ∀ s, PureExp.mem S s → s≤M := fun s sm => (bd s sm).2
  have long : 13<p ∧ M+6<p := by
    have key : ¬ p≤13 ∧ ¬ p≤2*M+8 :=
      ⟨fun l => Nat.not_lt_of_le (Nat.le_trans f (Nat.pow_le_pow_left l c))
          (Delay.slower hc b (.inl rfl)),
       fun l => Nat.not_lt_of_le f (Delay.slower hc b (.inr l))⟩
    omega
  have pg : Pure (fun n => g n=0) 13 := z.symm ▸ pw
  have ne : ¬ Pure g 13 := fun p13 =>
    Nat.not_lt_of_le (lp.2 _ (Delay.asTail p13)) long.1
  refine ⟨?_,?_,?_,?_⟩
  · rw [← z]
    rcases PureGame.boundary13 hs sg pg ne with ⟨w,_⟩|⟨w,_⟩
    · exact .inl (funext fun n => propext (w n))
    exact .inr (funext fun n => propext (w n))
  · apply Delay.seven (W:=W) (c:=c)
    refine ⟨hc,pw,lw,?_⟩
    intro N
    obtain ⟨L,v,B,d,j,m,e,l,u,a,w,_,y,t,r⟩ := ex N
    exact ⟨L,v,B,d,j,m,e,l,u,a,w,y,t,r⟩
  · apply Delay.lower_height hc
    intro N
    obtain ⟨L,v,B,d,j,_,_,_,u,a,w,cap,_,t,r⟩ := ex N
    exact ⟨PureExp.mem L,v,B,d,j,fun s sL => (u s sL).1,
      fun s sL => (u s sL).2,a,w.symm ▸ pw,cap,t,r⟩
  intro eq
  by_cases small : S.length≤7
  · have := seven4 (L:=S) hs sg (z.trans eq) ub lp small
    omega
  omega

/-- Exactly which words of least pure outcome period 13 permit
    pure exponential growth, and a uniform cap of six suffices. -/
theorem words (W : Nat → Prop) :
    ((∃ k H c, Feasible W k H c) ↔ W=PureExp.profile ∨ W=Four.profile) ∧
    ((∃ k c, Feasible W k 6 c) ↔ W=PureExp.profile ∨ W=Four.profile) := by
  have e : (W=PureExp.profile ∨ W=Four.profile) → ∃ k c, Feasible W k 6 c := by
    rintro (rfl|rfl)
    · exact ⟨_,_,height_six_one⟩
    exact ⟨_,_,second_word⟩
  constructor
  · constructor
    · rintro ⟨k,H,c,h⟩
      exact (restrict h).1
    intro w
    obtain ⟨k,c,a⟩ := e w
    exact ⟨k,6,c,a⟩
  · refine ⟨?_,e⟩
    rintro ⟨k,c,h⟩
    exact (restrict h).1

def HeightPossible (H : Nat) : Prop := ∃ W k c, Feasible W k H c

theorem optimal_height :
    HeightPossible 5 ∧ ∀ H, HeightPossible H → 5≤H := by
  refine ⟨⟨_,_,_,height_five⟩,?_⟩
  rintro H ⟨W,k,c,h⟩
  exact (restrict h).2.2.1

theorem main :
    (HeightPossible 5 ∧ ∀ H, HeightPossible H → 5≤H) ∧
    Feasible Four.profile 85 5 52416 ∧
    (∀ W, (∃ k H c, Feasible W k H c) ↔ W=PureExp.profile ∨ W=Four.profile) ∧
    (∀ W, (∃ k c, Feasible W k 6 c) ↔ W=PureExp.profile ∨ W=Four.profile) ∧
    (∀ W k H c, Feasible W k H c → 7≤k ∧ 5≤H ∧ (W=Four.profile → 8≤k)) ∧
    Feasible PureExp.profile 46 6 27456 ∧ Feasible PureExp.profile 43 7 17472 ∧
    Feasible Four.profile 81 6 19968 ∧ Feasible PureExp.profile 77 6 22464 :=
  ⟨optimal_height,height_five,fun W => (words W).1,fun W => (words W).2,fun _ _ _ _ h => (restrict h).2,
    height_six_one,count_upper,second_word,height_six_pair⟩

end Height13
