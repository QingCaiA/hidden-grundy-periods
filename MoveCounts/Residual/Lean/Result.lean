import Priority
import Multiple
namespace Oct
open PureGame PureGame.Rigidity Delay Height13 Seven

theorem both {S g a M p A} (B : Board S g) (ha : Nine S a)
    (ch : A ∈ choices7) (pr : Prefix S A)
    (sub : ∀ x ∈ ten, S x) (least : Least g p) (ub : ∀ s, S s → s≤M)
    (big : 2*M+8<p) :
    (∃ u, S u ∧ Wing u) ∧ (∃ v, S v ∧ Back a v) := by
  have small (e : g=Flip.g a) : False := by
    rw [e] at least
    have := least.2 _ (Flip.spec ha.1).1.1
    have := ub _ ha.2.1
    omega
  have pos := ha.1
  constructor
  · apply Classical.byContradiction
    intro no
    have f (s) (ss : S s) : ¬Wing s := fun t => no ⟨s,ss,t⟩
    exact small (lockSide B ha sub (.inl fun s ss m => by have := f _ ss;unfold Wing at *;omega)
      fun s ss m => no ⟨s,ss,by unfold Wing;omega⟩)
  apply Classical.byContradiction
  intro no
  have one : Single S a := fun s ss r => Classical.byContradiction fun h => no ⟨s,ss,h,r⟩
  by_cases ex : ∃ s, S s ∧ s%13=4
  · obtain ⟨u,su,mu⟩ := ex
    let q := 13*a-4+u
    have side : Covered S q 9 ∧ Covered S q 11 := by
      constructor
      · intro s ss m
        exact ⟨u,su,.inl (by unfold q;rw [one s ss (.inl m)])⟩
      intro s ss m
      have := one s ss (.inr m)
      omega
    obtain ⟨hp,N,r⟩ := least.1
    have h := paired7 B.pos B.mex hp (a:=N) r ub ch pr B.safe (q:=q)
      (by unfold q;omega) (by unfold q;omega) (.inl side)
    have := least.2 q ⟨by unfold q;omega,N,h⟩
    have := ub _ ha.2.1
    have := ub _ su
    unfold q at *
    omega
  exact small (lockSide B ha sub (.inr one) fun s ss m => ex ⟨s,ss,m⟩)

def Remains (S : Nat → Prop) :=
  ∃ a u v, Nine S a ∧ Wing u ∧ u≠v ∧
    ((Pieces S ten a u v ∧ Back a v ∧ ¬S 11 ∧
      (v%13=11 → 13*a-2<v) ∧ Lead a u v ∧
      (u%13=4 → ¬Mirror S (13*a-4+u) v)) ∨
     (Pieces S eleven a u v ∧ Wing v ∧ u%13=4 ∧ ¬S 10))

theorem sevenSide {L : List Nat} {g M p A} (B : Board (Delay.mem L) g)
    (ch : A ∈ choices7) (pr : Prefix (Delay.mem L) A)
    (tr : ∃ s, Delay.mem L s ∧ (s%13=4 ∨ s%13=9))
    (size : L.length≤8) (least : Least g p) (ub : ∀ s, Delay.mem L s → s≤M)
    (big : 2*M+8<p) : Remains (Delay.mem L) := by
  have hw := word_of_prefix B.pos B.mex pr (verify7 A ch)
  have x : g 8=4 := by rw [← hw.2 8 (by decide)];rfl
  have y : g 10=3 := by rw [← hw.2 10 (by decide)];rfl
  obtain ⟨a,ha⟩ := pick (B.needNine y tr)
  have pos := ha.1
  have spec : (∀ x ∈ ten, Delay.mem L x) ∨ (∀ x ∈ eleven, Delay.mem L x) := by
    have h : (∀ x ∈ ten, x<13 ∧ x∈A) ∨ (∀ x ∈ eleven, x<13 ∧ x∈A) :=
      (show ∀ D ∈ choices7, (∀ x ∈ ten, x<13 ∧ x∈D) ∨
        (∀ x ∈ eleven, x<13 ∧ x∈D) by decide +kernel) A ch
    exact h.imp (fun t i m => (pr i (t i m).1).mpr (t i m).2)
      (fun t i m => (pr i (t i m).1).mpr (t i m).2)
  rcases spec with sub|sub
  · obtain ⟨⟨u,su,wu⟩,⟨v,sv,bv⟩⟩ := both B ha ch pr sub least ub big
    unfold Wing at wu
    unfold Back at bv
    have ps := fill ha size sub (.inl rfl) su sv (by simp [ten];omega)
      (by simp [ten];omega) (by omega) bv.1 (by omega)
    have thin : Thin (Delay.mem L) := by
      intro r s sr ss nr ns mr ms
      have h := (ps _).mp sr
      have k := (ps _).mp ss
      simp [ten] at h k
      omega
    refine ⟨a,u,v,ha,wu,by omega,.inl ⟨ps,bv,?_,?_,?_,?_⟩⟩
    · intro st
      exact forbidLeft B ha thin (b:=1) (d:=1) (j:=0) st (by decide) (by decide) pos rfl x y
    · intro m
      by_cases e : 13*a-2<v
      · exact e
      let b := v/13+1
      have eq : v=13*b-2 := by unfold b;omega
      exact False.elim (forbidLeft B ha thin (b:=b) (d:=b) (j:=0) (by rwa [←eq])
        (by omega) (by omega) (by omega) rfl x y)
    · apply lead B ha sub thin ps wu bv
      intro e
      rw [e] at least
      have := least.2 _ (Flip.spec ha.1).1.1
      have := ub _ ha.2.1
      omega
    intro mu mirror
    let q := 13*a-4+u
    have side (s) (ss : Delay.mem L s) (r : s%13=9 ∨ s%13=11) : Mirror (Delay.mem L) q s := by
      rcases (ps _).mp ss with m|e|e|e
      · simp [ten] at m;omega
      · exact ⟨u,su,.inl (by unfold q;rw [e])⟩
      · omega
      exact e.symm ▸ mirror
    obtain ⟨hp,N,r⟩ := least.1
    have h := paired7 B.pos B.mex hp (a:=N) r ub ch pr B.safe (q:=q)
      (by unfold q;omega) (by unfold q;omega) (.inl ⟨fun s ss m => side s ss (.inl m),
        fun s ss m => side s ss (.inr m)⟩)
    have := least.2 q ⟨by unfold q;omega,N,h⟩
    have := ub _ ha.2.1
    have := ub _ su
    unfold q at *
    omega
  obtain ⟨j,u,v,n,w,e,case⟩ := short B ha size sub x y
  rcases case with h|h
  · exact False.elim (h.2.2.1 (sub 11 (by decide)))
  exact ⟨j,u,v,n,w,e,.inr h⟩

theorem fourSharp {L : List Nat} {g M p} (hs : Positive (Delay.mem L))
    (sg : IsSG (Delay.mem L) g) (pr : Prefix (Delay.mem L) choice4)
    (safe : Avoids (Delay.mem L) [0,1,3,4,9,10,12])
    (ub : ∀ s, Delay.mem L s → s≤M) (pu : Pure g p) (least : Least g p)
    (small : L.length≤8) : p≤max 13 (M+6) ∨
      ∃ d a b, Layout (Delay.mem L) d a b ∧ Span a b (a+d) ∧
        Pure g (13*(a+d)) ∧ p = 13*(a+d) ∧ b ∣ a+d ∧ p+38≤2*M := by
  by_cases h : p≤max 13 (M+6)
  · exact .inl h
  obtain ⟨d,a,b,lay⟩ := layout2 hs sg pr safe ub least (by omega) (by omega) small
  obtain ⟨G,st⟩ := build hs sg pr safe pu lay
  have ab := lay.2.2.1
  have e := SeedLift.forced G ab
  have t := period G st e
  have := least.2 _ (asTail t)
  have u := ub _ ((lay.2.2.2 (13*d+6)).mpr (.inr (.inl rfl)))
  have w := ub _ ((lay.2.2.2 (13*b-6)).mpr (.inr (.inr (.inr rfl))))
  have eq : p=13*(a+d) := by
    obtain ⟨l,z⟩ := divides least (asTail t)
    have := G.aa
    cases l with
    | zero => rw [Nat.mul_zero] at z;omega
    | succ l =>
      cases l with
      | zero => rw [Nat.mul_one] at z;omega
      | succ l => rw [Nat.mul_succ,Nat.mul_succ] at z;omega
  rcases G.multiple ab st with dv|smallP
  · refine .inr ⟨d,a,b,lay,(G.seedTest ab).mp e,t,eq,dv,?_⟩
    obtain ⟨k,r⟩ := dv
    cases k with
    | zero => rw [Nat.mul_zero] at r;omega
    | succ k =>
      cases k with
      | zero => rw [Nat.mul_one] at r;omega
      | succ k => rw [Nat.mul_succ,Nat.mul_succ] at r;omega
  have := least.2 _ (asTail smallP)
  omega

theorem reduce {L : List Nat} {g M p} (hs : Positive (Delay.mem L))
    (sg : IsSG (Delay.mem L) g) (ub : ∀ s, Delay.mem L s → s≤M)
    (win : Pure (fun n => g n=0) 13) (pu : Pure g p) (least : Least g p)
    (small : L.length≤8) (large : max 13 (2*M+8)<p) :
    Losses g 7 ∧ Remains (Delay.mem L) := by
  have ne : ¬Pure g 13 := fun e => by have := least.2 _ (asTail e);omega
  rcases (classify13 hs sg).mp ⟨win,ne⟩ with ⟨⟨A,ch,pr⟩,sf,tr⟩|⟨pr,sf⟩
  · have hw := word_of_prefix hs sg pr (verify7 A ch)
    have l : Losses g 7 := by
      rcases (boundary13_iff hs sg win).mp ne with h|h
      · exact h.1
      have m := h.2.1.2 4 (by decide)
      have u := hw.2 4 (by decide)
      exact False.elim (by change 0=g 4 at m;change 2=g 4 at u;omega)
    exact ⟨l,sevenSide (makeBoard hs sg ch pr sf pu) ch pr tr small least ub (by omega)⟩
  rcases fourSharp hs sg pr sf ub pu least small with h|⟨_,_,_,_,_,_,_,_,h⟩ <;> omega

def WordAt (j : Nat) (n : Nat) : Prop := n%13=0 ∨ n%13=1 ∨ n%13=j

theorem family {W c} (h : Hides W 8 c) :
    W=WordAt 7 ∧ ∀ N, ∃ (L : List Nat) (g : Nat → Nat) (M p : Nat),
      N≤M ∧ M∈L ∧ L.Nodup ∧ L.length=8 ∧ (∀ s ∈ L, 0<s ∧ s≤M) ∧
      IsSG (Delay.mem L) g ∧ (fun n => g n=0)=W ∧ Pure g p ∧ Least g p ∧
      2^M≤p^c ∧ Remains (Delay.mem L) ∧ max 13 (2*M+8)<p := by
  obtain ⟨hc,win,_,ex⟩ := h
  have step (N) : W=WordAt 7 ∧ ∃ (L : List Nat) (g : Nat → Nat) (M p : Nat),
      N≤M ∧ M∈L ∧ L.Nodup ∧ L.length=8 ∧ (∀ s ∈ L, 0<s ∧ s≤M) ∧
      IsSG (Delay.mem L) g ∧ (fun n => g n=0)=W ∧ Pure g p ∧ Least g p ∧
      2^M≤p^c ∧ Remains (Delay.mem L) ∧ max 13 (2*M+8)<p := by
    obtain ⟨L,g,M,p,b,m,nd,len,ok,sg,eq,pu,l,rate⟩ := ex (max N (c*(4*c+8)))
    have large : max 13 (2*M+8)<p := by
      have := Nat.le_mul_of_pos_left (4*c+8) hc
      exact Nat.lt_of_not_ge (fun h => Nat.not_lt_of_le rate (slower hc (by omega) (by omega)))
    rw [←eq] at win
    obtain ⟨u,v⟩ := reduce (fun s ss => (ok s ss).1) sg (fun s ss => (ok s ss).2)
      win pu l (by omega) large
    exact ⟨eq.symm.trans (funext fun i => propext (u i)),L,g,M,p,by omega,m,nd,len,ok,sg,eq,pu,l,rate,v,large⟩
  exact ⟨(step 0).1,fun N => (step N).2⟩

theorem noFour (c) : ¬Hides (WordAt 4) 8 c := by
  intro h
  have e := congrFun (family h).1 4
  exact (show ¬WordAt 7 4 by unfold WordAt;omega) (e.mp (by unfold WordAt;omega))

end Oct
