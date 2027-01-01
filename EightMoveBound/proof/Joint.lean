import Branches
import ReduceSix
noncomputable section
namespace ZSix
open PureGame PureGame.Rigidity Delay Seven Oct
set_option maxHeartbeats 2500000

theorem narrow {S g M p} (hs : Positive S) (sg : IsSG S g)
    (win : Pure (fun n => g n=0) 13) (pu : Pure g p) (least : Least g p)
    (ub : ∀ s, S s → s≤M) (big : max 13 (3*M)<p) (rem : Remains S)
    (no : ∀ i j, ¬Aligned8.rule S i j) :
    OneLeft S g ∨ TwoLeft S g ∨ FiveLeft S g := by
  have nh : ¬ Pure g 13 := fun t => by have := least.2 _ (asTail t);omega
  obtain ⟨a,u,v,ha,wu,ne,h⟩ := rem
  have s3 : S 3 := h.elim (fun x => (x.1 3).mpr (.inl (by decide)))
    (fun x => (x.1 3).mpr (.inl (by decide)))
  rcases (classify13 hs sg).mp ⟨win,nh⟩ with ⟨⟨A,ch,pr⟩,sf,_⟩|⟨pr,_⟩
  · have F := fieldOf hs sg ch pr sf pu
    have no4 : ¬S 4 := fun t => (show ∀ L ∈ choices7, 4 ∉ L by decide +kernel) A ch
      ((pr 4 (by decide)).mp t)
    rcases h with ⟨ps,bv,nv,late,lead,_⟩|⟨ps,wv,mu,_⟩
    · exact (ordLeft F ha no4 wu ps bv nv late lead least ub (by omega) no).elim Or.inl
        (fun t => .inr (.inl t))
    have su := (ps u).mpr (.inr (.inr (.inl rfl)))
    have sv := (ps v).mpr (.inr (.inr (.inr rfl)))
    have nu : u≠4 := fun e => no4 (e ▸ su)
    have nv : v≠4 := fun e => no4 (e ▸ sv)
    let r := u/13
    let b := v/13
    have hu : u=13*r+4 := by unfold r;omega
    have hr : 0<r := by omega
    unfold Wing at wv
    rcases wv.2 with m|m
    · have hv : v=13*b+2 := by unfold b;omega
      have hb : 0<b := by omega
      rw [hu,hv] at ps
      exact .inr (.inr (cutFive (a:=a) (r:=r) (b:=b) ⟨F,ha,hr,hb,ps⟩ least ub (by omega)))
    have hv : v=13*b+4 := by unfold b;omega
    have hb : 0<b := by omega
    rw [hu,hv] at ps
    by_cases rb : r<b
    · exact False.elim (sixth (a:=a) (r:=r) (b:=b) ⟨F,ha,hr,rb,ps⟩)
    have rev : Pieces S eleven a (13*b+4) (13*r+4) := by
      intro s;rw [ps];exact or_congr Iff.rfl (or_congr Iff.rfl or_comm)
    exact False.elim (sixth (a:=a) (r:=b) (b:=r) ⟨F,ha,hb,by omega,rev⟩)
  exact False.elim ((show 3 ∉ choice4 by decide) ((pr 3 (by decide)).mp s3))

abbrev Kind := (Nat → Prop) → (Nat → Nat) → Prop
def Trials (W : Nat → Prop) (c : Nat) (R : Kind) :=
  ∀ N : Nat, ∃ (L : List Nat) (g : Nat → Nat) (M p : Nat),
    N≤M ∧ M∈L ∧ L.Nodup ∧ L.length=8 ∧ (∀ s ∈ L, 0<s ∧ s≤M) ∧
    IsSG (Delay.mem L) g ∧ (fun n => g n=0)=W ∧ Pure g p ∧ Least g p ∧
    2^M≤p^c ∧ Oct.Remains (Delay.mem L) ∧ 3*M<p ∧
    (∀ a b, ¬Aligned8.rule (Delay.mem L) a b) ∧ R (Delay.mem L) g

theorem residual {W c} (h : Delay.Hides W 8 c) :
    W=PureExp.profile ∧ Trials W c (fun S g => OneLeft S g ∨ TwoLeft S g ∨ FiveLeft S g) := by
  obtain ⟨word,body⟩ := EightCheck.residual h
  refine ⟨word,fun N => ?_⟩
  obtain ⟨L,g,M,p,lo,mem,nd,len,steps,sg,eq,pu,least,rate,rem,big,no⟩ := body (max N 13)
  have win := h.2.1
  rw [←eq] at win
  exact ⟨L,g,M,p,by omega,mem,nd,len,steps,sg,eq,pu,least,rate,rem,big,no,
    narrow (fun s m => (steps s m).1) sg win pu least (fun s m => (steps s m).2) (by omega) rem no⟩

theorem fork {W c} {A B : Kind} (h : Trials W c (fun S g => A S g ∨ B S g)) :
    Trials W c A ∨ Trials W c B := by
  by_cases a : Trials W c A
  · exact .inl a
  right
  intro N
  apply Classical.byContradiction
  intro nb
  apply a
  intro n
  obtain ⟨L,g,M,p,lo,m,d,l,t,s,e,u,w,y,r,b,k,z⟩ := h (max n N)
  rcases z with i|i
  · exact ⟨L,g,M,p,by omega,m,d,l,t,s,e,u,w,y,r,b,k,i⟩
  exact False.elim (nb ⟨L,g,M,p,by omega,m,d,l,t,s,e,u,w,y,r,b,k,i⟩)

theorem main (W : Nat → Prop) (c : Nat) :
    Delay.Hides W 8 c ↔
    W=PureExp.profile ∧ 0<c ∧ Pure W 13 ∧ Least W 13 ∧
      (Trials W c OneLeft ∨ Trials W c TwoLeft ∨ Trials W c FiveLeft) := by
  constructor
  · intro h
    obtain ⟨eq,rows⟩ := residual h
    refine ⟨eq,h.1,h.2.1,h.2.2.1,?_⟩
    rcases fork (A:=OneLeft) (B:=fun S g => TwoLeft S g ∨ FiveLeft S g) rows with u|u
    · exact .inl u
    exact .inr (fork u)
  rintro ⟨_,hc,wp,wl,z⟩
  have back (R : Kind) (t : Trials W c R) : Delay.Hides W 8 c := by
    refine ⟨hc,wp,wl,fun N => ?_⟩
    obtain ⟨L,g,M,p,lo,mem,nd,len,steps,sg,eq,pu,least,rate,_⟩ := t N
    exact ⟨L,g,M,p,lo,mem,nd,len,steps,sg,eq,pu,least,rate⟩
  exact z.elim (back _) (fun h => h.elim (back _) (back _))
end ZSix
