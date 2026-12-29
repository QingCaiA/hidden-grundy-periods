import Family
import PureGame.Rigidity
namespace PureExp
open PureGame
set_option exponentiation.threshold 23000

/-- An infinite collection indexed by a lower bound N on the maximum move.
    The word, the exact number of distinct moves and a uniform exponential
    rate are all chosen before N. Both periods start at the empty heap. -/
def Hides (d : Nat) : Prop :=
  ∃ (W : Nat → Prop) (k c : Nat), 0<c ∧ Pure W d ∧ Least W d ∧
    ∀ N : Nat, ∃ (S : List Nat) (g : Nat → Nat) (M p : Nat),
      N≤M ∧ M ∈ S ∧ S.Nodup ∧ S.length=k ∧
      (∀ s ∈ S, 0<s ∧ s≤M) ∧ IsSG (mem S) g ∧
      (fun i => g i=0)=W ∧ Pure g p ∧ Least g p ∧ 2^M ≤ p^c

/-- An even weaker requirement, with no restriction on the number of moves
    or on how the rules or the outcome word vary. -/
def Unbounded (d : Nat) : Prop :=
  ∀ B : Nat, ∃ (S : Nat → Prop) (g : Nat → Nat) (p : Nat),
    Positive S ∧ IsSG S g ∧ Pure (fun i => g i=0) d ∧ Least g p ∧ B < p

theorem exponential_unbounded {d : Nat} (h : Hides d) : Unbounded d := by
  obtain ⟨W,k,c,_,pure,_,ex⟩ := h
  intro B
  obtain ⟨S,g,M,p,big,_,_,_,bounds,sg,eq,_,least,rate'⟩ := ex (B^c)
  have large : B^c < p^c :=
    Nat.lt_of_le_of_lt big (Nat.lt_of_lt_of_le Nat.lt_two_pow_self rate')
  refine ⟨mem S,g,p,fun s w => (bounds s w).1,sg,?_,least,?_⟩
  · rwa [eq]
  · exact Nat.lt_of_not_ge (fun e => Nat.not_le_of_lt large (Nat.pow_le_pow_left e c))

theorem lower {d : Nat} (h : Unbounded d) : 13≤d := by
  obtain ⟨S,g,p,hs,hg,hp,least,gt⟩ := h d
  apply Nat.le_of_not_gt
  intro lt
  have e := rigidity hs hg hp (by omega)
  have le := least.2 d ⟨e.1,0,fun i _ => e.2 i⟩
  omega

theorem upper : Hides 13 := by
  refine ⟨profile,49,22464,by decide,pure_profile,profile_least,?_⟩
  intro N
  let n := N+2
  have hn : 2≤n := by unfold n;omega
  obtain ⟨nd,len,m,b⟩ := move_ok hn
  obtain ⟨_,h,_,z,_⟩ := game hn
  obtain ⟨p,f⟩ := from_zero hn
  exact ⟨steps n,values n,maxMove n,lengthG n,by unfold maxMove n;omega,m,nd,len,b,h,z,p,
    ⟨⟨p.1,0,fun i _ => p.2 i⟩,fun q hq => Nat.le_of_dvd hq.1 (f q hq)⟩,rate (n:=n) hn⟩

theorem minimum : Hides 13 ∧ ∀ d, Hides d → 13≤d :=
  ⟨upper,fun _ h => lower (exponential_unbounded h)⟩

/-- One fixed list and just one varying move suffice, including exact
    onset zero, fundamental periods and exclusion of smaller tail periods. -/
theorem joint :
    (Hides 13 ∧ ∀ d, Hides d → 13≤d) ∧
    Pure profile 13 ∧ Least profile 13 ∧ common.Nodup ∧ common.length=48 ∧
    ∀ n : Nat, 2≤n →
      let M := 22464*n-14064
      let S := M :: common
      let G := values n
      let P := 22464*n*2^n
      S.Nodup ∧ S.length=49 ∧ M ∈ S ∧ (∀ s ∈ S, 0<s ∧ s≤M) ∧
      IsSG (mem S) G ∧ (∀ g, IsSG (mem S) g → g=G) ∧
      (∀ i, G i=0 ↔ i%13=0 ∨ i%13=1 ∨ i%13=7) ∧
      (∀ i, G i≤10) ∧ G 112=10 ∧
      Pure G P ∧ Least G P ∧ (∀ d N, R16.Rep G d N ↔ 0<d ∧ P ∣ d) ∧
      2^M ≤ P^22464 := by
  refine ⟨minimum,pure_profile,profile_least,base_ok.2.1,base_ok.1,?_⟩
  intro n hn
  obtain ⟨nd,sz,m,b⟩ := move_ok hn
  obtain ⟨_,g,u,_,bd,v,_⟩ := game hn
  obtain ⟨p,f⟩ := from_zero hn
  refine ⟨nd,sz,m,b,g,u,zero (source n),bd,v,p,
    ⟨⟨p.1,0,fun i _ => p.2 i⟩,fun q hq => Nat.le_of_dvd hq.1 (f q hq)⟩,?_,rate (n:=n) hn⟩
  intro d N
  exact (spectrum hn d N).trans (and_congr_right fun _ =>
    ⟨fun w => w.1, fun w => ⟨w,Nat.zero_le _⟩⟩)

end PureExp
