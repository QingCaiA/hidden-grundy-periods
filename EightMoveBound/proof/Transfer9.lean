import Shapes9
namespace Ninth
open PureGame PureGame.Rigidity Delay Oct Seven
set_option maxHeartbeats 2400000

variable {W : Nat → Prop} {j p c M : Nat} {L : List Nat} {g : Nat → Nat}

def EightLimit : Prop :=
  ∀ (T : List Nat) (f : Nat → Nat) (m t : Nat),
    13≤m → T.length≤8 → Positive (Delay.mem T) → IsSG (Delay.mem T) f →
    (∀ r, Delay.mem T r → r≤m) → Pure (fun i => f i=0) 13 → Pure f t → Least f t → t≤3*m

theorem irreducible (small : EightLimit) (D : Model j (Delay.mem L) g)
    (nd : L.Nodup) (len : L.length=9) (pu : Pure g p) (lp : Least g p)
    (bd : ∀ s, Delay.mem L s → s≤M) (hi : 13≤M) (big : 3*M<p) :
    Essential j (Delay.mem L) g p := by
  intro s sm free
  apply Classical.byContradiction
  intro no
  let T := L.erase s
  have del (t) : Delay.mem T t ↔ Delay.mem L t ∧ t≠s := by
    change t ∈ L.erase s ↔ t ∈ L ∧ t≠s
    rw [List.Nodup.mem_erase_iff nd,and_comm]
  have le : T.length≤8 := by
    unfold T
    rw [List.length_erase_of_mem sm,len];decide
  obtain ⟨f,sg,h,u,l⟩ := shrink D.pat (changePattern D.pat free del) D.pos del bd
    (by omega : M<p) (D.cert pu lp) no
  exact Nat.not_le_of_lt big (small T f M p hi le
    (fun t m => D.pos t ((del t).mp m).1) sg (fun t m => bd t ((del t).mp m).1) h u l)

def Candidate (j : Nat) (S : Nat → Prop) (f : Nat → Nat) (M p : Nat) :=
  Pattern j S ∧ Certificate j S f p ∧ Essential j S f p ∧
    ((j=4 ∧ Filter4 S f M) ∨ (j=7 ∧ Filter7 S f M))

theorem select (small : EightLimit) (pos : Positive (Delay.mem L)) (sg : IsSG (Delay.mem L) g)
    (nd : L.Nodup) (len : L.length=9) (win : Pure (fun n => g n=0) 13)
    (pu : Pure g p) (lp : Least g p) (bd : ∀ s, Delay.mem L s → s≤M)
    (hi : 13≤M) (big : 3*M<p) :
    ∃ j, (fun n => g n=0)=WordAt j ∧ Candidate j (Delay.mem L) g M p := by
  have ne : ¬Pure g 13 := fun h => by have := lp.2 _ (asTail h);omega
  have ex : ∃ j, Pattern j (Delay.mem L) := by
    rcases (classify13 pos sg).mp ⟨win,ne⟩ with ⟨h,s,_⟩|⟨h,s⟩
    · exact ⟨7,.inr ⟨rfl,h,s⟩⟩
    exact ⟨4,.inl ⟨rfl,h,s⟩⟩
  obtain ⟨j,pat⟩ := ex
  have D := project pat pos sg
  have e := irreducible small D nd len pu lp bd hi big
  refine ⟨j,funext fun n => propext (D.loss n),pat,D.cert pu lp,e,?_⟩
  rcases pat with ⟨rfl,_⟩|⟨rfl,_⟩
  · exact .inl ⟨rfl,choose4 D pu lp bd hi big e⟩
  exact .inr ⟨rfl,choose7 D pu lp bd hi big e⟩

def Trials (j c : Nat) :=
  ∀ N : Nat, ∃ (L : List Nat) (f : Nat → Nat) (M p : Nat),
    N≤M ∧ 13≤M ∧ M∈L ∧ L.Nodup ∧ L.length=9 ∧
    (∀ s ∈ L, 0<s ∧ s≤M) ∧ 3*M<p ∧ 2^M≤p^c ∧ Candidate j (Delay.mem L) f M p

theorem faster (hc : 0<c) (lo : (c*2)*(4*(c*2)+8)≤M) (fast : 2^M≤p^c) : 3*M<p := by
  apply Nat.lt_of_not_ge
  intro le
  have sq : 2^(M*2) ≤ p^(c*2) := by
    rw [Nat.pow_mul,Nat.pow_mul]
    exact Nat.pow_le_pow_left fast 2
  exact Nat.not_lt_of_le sq (Delay.slower (c:=c*2) (M:=M*2)
    (by omega) (by omega) (.inr (by omega)))

theorem forward (small : EightLimit) (h : Hides W 9 c) :
    0<c ∧ ((W=WordAt 4 ∧ Trials 4 c) ∨ (W=WordAt 7 ∧ Trials 7 c)) := by
  obtain ⟨hc,pw,_,ex⟩ := h
  have get (N : Nat) : ∃ j, W=WordAt j ∧ (j=4 ∨ j=7) ∧
      ∃ (L : List Nat) (f : Nat → Nat) (M p : Nat),
        N≤M ∧ 13≤M ∧ M∈L ∧ L.Nodup ∧ L.length=9 ∧
        (∀ s ∈ L, 0<s ∧ s≤M) ∧ 3*M<p ∧ 2^M≤p^c ∧ Candidate j (Delay.mem L) f M p := by
    obtain ⟨L,g,M,p,b,m,nd,len,steps,sg,eq,pu,l,rate⟩ := ex (N+13+(c*2)*(4*(c*2)+8))
    have big := faster hc (by omega : (c*2)*(4*(c*2)+8)≤M) rate
    rw [←eq] at pw
    obtain ⟨j,w,r⟩ := select small (fun s z => (steps s z).1) sg nd len pw pu l
      (fun s z => (steps s z).2) (by omega) big
    exact ⟨j,eq.symm.trans w,r.2.2.2.imp And.left And.left,L,g,M,p,by omega,by omega,
      m,nd,len,steps,big,rate,r⟩
  refine ⟨hc,?_⟩
  have sep : WordAt 4 ≠ WordAt 7 := by
    intro eq
    exact (show ¬WordAt 7 4 by unfold WordAt;omega) ((congrFun eq 4).mp (by unfold WordAt;omega))
  by_cases u : W=WordAt 4
  · refine .inl ⟨u,fun N => ?_⟩
    obtain ⟨j,w,e,t⟩ := get N
    rcases e with rfl|rfl
    · exact t
    exact False.elim (sep (u.symm.trans w))
  have t (N) := get N
  obtain ⟨j,w,e,_⟩ := t 0
  rcases e with rfl|rfl
  · contradiction
  refine .inr ⟨w,fun N => ?_⟩
  obtain ⟨k,hk,q,r⟩ := t N
  rcases q with rfl|rfl
  · contradiction
  exact r

theorem backward (hc : 0<c) (h : Trials j c) : Hides (WordAt j) 9 c := by
  have all (N : Nat) : ∃ (L : List Nat) (g : Nat → Nat) (M p : Nat),
      N≤M ∧ M∈L ∧ L.Nodup ∧ L.length=9 ∧ (∀ s ∈ L, 0<s ∧ s≤M) ∧
      IsSG (Delay.mem L) g ∧ (fun n => g n=0)=WordAt j ∧ Pure g p ∧ Least g p ∧
      2^M≤p^c ∧ Pure (WordAt j) 13 ∧ Least (WordAt j) 13 := by
    obtain ⟨L,f,M,p,lo,_,m,nd,len,steps,big,rate,pat,cert,_⟩ := h N
    have pos : Positive (Delay.mem L) := fun s z => (steps s z).1
    obtain ⟨g,sg,loss,pu,sp,_⟩ := decode pat pos (fun s z => (steps s z).2) (by omega : M<p) cert
    have eq : (fun n => g n=0)=WordAt j := funext fun n => propext (loss n)
    have a := (project pat pos sg).word
    rw [eq] at a
    exact ⟨L,g,M,p,lo,m,nd,len,steps,sg,eq,pu,sp.1,rate,a⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,w,l⟩ := all 0
  refine ⟨hc,w,l,fun N => ?_⟩
  obtain ⟨L,g,M,p,lo,m,nd,len,t,sg,eq,pu,lp,r,_⟩ := all N
  exact ⟨L,g,M,p,lo,m,nd,len,t,sg,eq,pu,lp,r⟩

end Ninth
