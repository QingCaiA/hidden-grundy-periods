import Pin
import CaseFour

namespace Seven
open PureGame PureGame.Rigidity Delay Height13

theorem z7 {L : List Nat} {g M p A} (hs : Positive (Delay.mem L))
    (sg : IsSG (Delay.mem L) g) (small : L.length≤7)
    (bound : ∀ s, Delay.mem L s → s≤M) (pure : Pure g p) (least : Least g p)
    (ch : A ∈ choices7) (pr : Prefix (Delay.mem L) A)
    (sf : Avoids (Delay.mem L) [0,1,6,7,12])
    (tr : ∃ s, Delay.mem L s ∧ (s%13=4 ∨ s%13=9)) :
    (∀ x ∈ ten, Delay.mem L x) ∧ ¬Delay.mem L 11 ∧
    ∃ a, Nine (Delay.mem L) a ∧
      ((g=Flip.g a ∧ p=26*a) ∨
        ((∃ t, Delay.mem L t ∧ t%13=4) ∧ p≤2*M)) := by
  have B := makeBoard hs sg ch pr sf pure
  have hw := word_of_prefix hs sg pr (verify7 A ch)
  have x : g 8=4 := by rw [← hw.2 8 (by decide)];rfl
  have y : g 10=3 := by rw [← hw.2 10 (by decide)];rfl
  obtain ⟨a,ha⟩ := pick (B.needNine y tr)
  obtain ⟨thin,sub,no⟩ := forceTen B ch pr ha small x y
  refine ⟨sub,no,a,ha,?_⟩
  by_cases ex : ∃ t, Delay.mem L t ∧ t%13=4
  · obtain ⟨t,st,mt⟩ := ex
    exact .inr ⟨⟨t,st,mt⟩,pair B ch pr ha small sub least bound st mt⟩
  have e := locked B ha thin sub small (fun t st mt => ex ⟨t,st,mt⟩)
  left
  refine ⟨e,?_⟩
  rw [e] at least
  have other := (Flip.spec ha.1).1
  exact Nat.le_antisymm (least.2 _ other.1) (other.2 _ least.1)

/-- The outcome period need not be least. No bound on the nimbers is assumed. -/
theorem bound {L : List Nat} {g M p} (hs : Positive (Delay.mem L))
    (sg : IsSG (Delay.mem L) g) (small : L.length≤7)
    (ub : ∀ s, Delay.mem L s → s≤M)
    (win : Pure (fun n => g n=0) 13) (pure : Pure g p) (least : Least g p) :
    p≤max 13 (2*M+8) := by
  by_cases e : Pure g 13
  · have := least.2 _ (asTail e)
    omega
  rcases (classify13 hs sg).mp ⟨win,e⟩ with ⟨⟨A,ch,pr⟩,sf,tr⟩|⟨pr,sf⟩
  · obtain ⟨_,_,a,ha,s⟩ := z7 hs sg small ub pure least ch pr sf tr
    have := ub _ ha.2.1
    rcases s with ⟨_,r⟩|⟨_,r⟩ <;> omega
  have := seven4 hs sg pr sf ub least small
  omega

theorem barrier {L : List Nat} {g M p c} (hs : Positive (Delay.mem L))
    (sg : IsSG (Delay.mem L) g) (ub : ∀ s, Delay.mem L s → s≤M)
    (win : Pure (fun n => g n=0) 13) (pure : Pure g p) (least : Least g p)
    (hc : 0<c) (big : c*(4*c+8)≤M) (fast : 2^M≤p^c) : 8≤L.length := by
  by_cases e : 8≤L.length
  · exact e
  have b := bound hs sg (by omega) ub win pure least
  have := Nat.le_mul_of_pos_left (4*c+8) hc
  exact False.elim (Nat.not_lt_of_le fast (slower hc big (by omega)))

theorem eight {W k c} (h : Hides W k c) : 8≤k := by
  obtain ⟨hc,win,_,ex⟩ := h
  obtain ⟨L,g,M,p,b,_,_,len,ok,sg,eq,pu,l,rate⟩ := ex (c*(4*c+8))
  rw [← eq] at win
  rw [← len]
  exact barrier (fun s ss => (ok s ss).1) sg (fun s ss => (ok s ss).2) win pu l hc b rate

theorem impossible (W : Nat → Prop) (c : Nat) : ¬ Hides W 7 c :=
  fun h => (show ¬8≤7 by decide) (eight h)

end Seven
