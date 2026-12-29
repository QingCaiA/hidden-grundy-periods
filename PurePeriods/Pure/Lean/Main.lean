import Threshold
import SmallFamily

namespace PureExp
open PureGame

/-- The fixed part, the zero word, the bound on nimbers and the rate are
    independent of the member. Exactly one move varies, and is the maximum. -/
def OneVariable (d k H c : Nat) : Prop :=
  0<c ∧ ∃ (W : Nat → Prop) (F : List Nat),
    Pure W d ∧ Least W d ∧ F.Nodup ∧ F.length+1=k ∧
    ∀ N : Nat, ∃ (M : Nat) (g : Nat → Nat) (p : Nat),
      N≤M ∧ (M :: F).Nodup ∧ (∀ s ∈ (M :: F), 0<s ∧ s≤M) ∧
      IsSG (mem (M :: F)) g ∧ (fun i => g i=0)=W ∧ (∀ i, g i≤H) ∧
      Pure g p ∧ Least g p ∧ 2^M ≤ p^c

theorem single_implies {d k H c : Nat} (h : OneVariable d k H c) : Hides d := by
  obtain ⟨pos,W,F,pw,lw,_,len,ex⟩ := h
  refine ⟨W,k,c,pos,pw,lw,?_⟩
  intro N
  obtain ⟨M,g,p,b,nd,m,sg,z,_,a,l,r⟩ := ex N
  exact ⟨M :: F,g,M,p,b,List.mem_cons_self,nd,by rw [List.length_cons,len],m,sg,z,a,l,r⟩

theorem one_fast : OneVariable 13 49 10 22464 := by
  obtain ⟨_,pw,lw,nd,len,all⟩ := joint
  refine ⟨by decide,profile,common,pw,lw,nd,by omega,?_⟩
  intro N
  obtain ⟨u,_,_,b,sg,_,z,m,_,pure,least,_,r⟩ := all (N+2) (by omega)
  exact ⟨22464*(N+2)-14064,values (N+2),22464*(N+2)*2^(N+2),by omega,
    u,b,sg,funext (fun i => propext (z i)),m,pure,least,r⟩

theorem one_small : OneVariable 13 45 7 39936 := by
  obtain ⟨nd,len,all⟩ := Compact.compact
  refine ⟨by decide,profile,Compact.common,pure_profile,profile_least,nd,by omega,?_⟩
  intro N
  obtain ⟨u,_,_,b,sg,_,z,m,_,pure,least,_,r⟩ := all (N+2) (by omega)
  exact ⟨39936*(N+2)-24975,Compact.values (N+2),39936*(N+2)*2^(N+2),by omega,
    u,b,sg,z,m,pure,least,r⟩

theorem threshold :
    (Hides 13 ∧ ∀ d, Hides d → 13≤d) ∧
    OneVariable 13 45 7 39936 ∧ OneVariable 13 49 10 22464 ∧
    (∀ d k H c, OneVariable d k H c → 13≤d) ∧
    (∀ d, Unbounded d → 13≤d) :=
  ⟨minimum,one_small,one_fast,fun _ _ _ _ h =>
    lower (exponential_unbounded (single_implies h)),fun _ => lower⟩

end PureExp
