import Result
import AlignedFamily
import Families

/- Agreement of the ordinary-game quantifiers with the exponential criterion. -/
namespace EightCheck
open PureGame PureGame.Rigidity Height13

theorem project {W k H c} (a : Height13.Feasible W k H c) :
    Delay.Hides W k c := by
  obtain ⟨hc,ph,lh,build⟩ := a
  refine ⟨hc,ph,lh,?_⟩
  intro N
  obtain ⟨S,g,M,p,lo,mem,nd,len,bd,sg,eq,_,pu,least,fast⟩ := build N
  exact ⟨S,g,M,p,lo,mem,nd,len,bd,sg,eq,pu,least,fast⟩

theorem onlySeven {W k c} (h : Delay.Hides W k c) (small : k ≤ 8) :
    W = PureExp.profile := by
  obtain ⟨hc,win,_,ex⟩ := h
  obtain ⟨S,g,M,p,lo,_,_,len,bd,sg,eq,pu,least,fast⟩ := ex (c*(4*c+8))
  have hs : Positive (Delay.mem S) := fun s z => (bd s z).1
  have ub : ∀ s, Delay.mem S s → s≤M := fun s z => (bd s z).2
  have big : 2*M+8<p := by
    apply Nat.lt_of_not_ge
    intro b
    exact Nat.not_lt_of_le fast (Delay.slower hc lo (.inr b))
  have mid := Nat.le_mul_of_pos_left (4*c+8) hc
  have nh : ¬ Pure g 13 := by
    intro per
    have := least.2 _ (Delay.asTail per)
    omega
  rw [←eq] at win ⊢
  rcases (classify13 hs sg).mp ⟨win,nh⟩ with ⟨⟨A,cA,pa⟩,_,_⟩ | ⟨pr,safe⟩
  · rcases boundary13 hs sg win nh with ⟨w,_⟩ | ⟨_,alt⟩
    · exact funext fun n => propext (w n)
    · have e : 3 ∈ A := (show ∀ L ∈ choices7, 3 ∈ L by decide +kernel) A cA
      exact False.elim ((show 3 ∉ choice4 by decide) ((alt 3 (by decide)).mp ((pa 3 (by decide)).mpr e)))
  · have key := Oct.SeedLift.four hs sg pr safe ub pu least (by omega)
    omega

theorem z4Bounds :
    (∀ k c, Delay.Hides Four.profile k c → 9 ≤ k) ∧
    Delay.Hides Four.profile 73 13936 := by
  refine ⟨?_,project Twin.ToFour.feasible⟩
  intro k c h
  apply Nat.le_of_not_gt
  intro small
  have eq := onlySeven h (by omega)
  have test : Four.profile 4 := by decide
  rw [eq] at test
  exact (show ¬ PureExp.profile 4 by decide) test

theorem z7Bounds :
    (∀ k c, Delay.Hides PureExp.profile k c → 8 ≤ k) ∧
    Delay.Hides PureExp.profile 39 12194 :=
  ⟨fun _ _ h => Seven.eight h, project Twin.ToFew.feasible⟩

theorem eightIff :
    (∃ W c, Delay.Hides W 8 c) ↔ ∃ c, Delay.Hides PureExp.profile 8 c := by
  constructor
  · rintro ⟨W,c,h⟩
    exact ⟨c,(onlySeven h (by decide)) ▸ h⟩
  · rintro ⟨c,h⟩
    exact ⟨_,_,h⟩

/-- The six shape reduction with the aligned two-parameter slice removed. -/
theorem residual {W c} (h : Delay.Hides W 8 c) :
    W=PureExp.profile ∧ ∀ N : Nat, ∃ (L : List Nat) (g : Nat → Nat) (M p : Nat),
      N≤M ∧ M∈L ∧ L.Nodup ∧ L.length=8 ∧ (∀ s ∈ L, 0<s ∧ s≤M) ∧
      IsSG (Delay.mem L) g ∧ (fun n => g n=0)=W ∧ Pure g p ∧ Least g p ∧
      2^M≤p^c ∧ Oct.Remains (Delay.mem L) ∧ 3*M<p ∧
      (∀ a b, ¬Aligned8.rule (Delay.mem L) a b) := by
  refine ⟨onlySeven h (by decide),fun N => ?_⟩
  obtain ⟨L,g,M,p,lo,mem,nd,len,steps,sg,eq,pu,least,rate,rem,_⟩ :=
    (Oct.family h).2 (max N ((c*2)*(4*(c*2)+8)))
  have big : 3*M<p := by
    apply Nat.lt_of_not_ge
    intro le
    have sq : 2^(M*2) ≤ p^(c*2) := by
      rw [Nat.pow_mul,Nat.pow_mul]
      exact Nat.pow_le_pow_left rate 2
    have hc := h.1
    exact Nat.not_lt_of_le sq (Delay.slower (c:=c*2) (M:=M*2) (by omega)
      (by omega) (.inr (by omega)))
  refine ⟨L,g,M,p,by omega,mem,nd,len,steps,sg,eq,pu,least,rate,rem,big,?_⟩
  intro a b hr
  have v := (Aligned8.linear (M:=M) hr sg least (fun s ss => (steps s ss).2)).2
  omega
end EightCheck
