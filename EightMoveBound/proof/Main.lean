import Arithmetic

namespace Seven
open PureGame PureGame.Rigidity Delay

theorem classify {L : List Nat} {g A a} (hs : Positive (Delay.mem L))
    (sg : IsSG (Delay.mem L) g) (ha : Nine (Delay.mem L) a) (ch : A ∈ choices7)
    (pr : Prefix (Delay.mem L) A) (sf : Avoids (Delay.mem L) [0,1,6,7,12])
    (small : L.length≤7) :
    (∃ p, Pure g p) ↔ ((∀ s ∈ ten, Delay.mem L s) ∧ ¬Delay.mem L 11 ∧
      ((∀ t, Delay.mem L t → Fits a t) ∨ ∃ b, 0<b ∧ Mixed (Delay.mem L) a b)) := by
  constructor
  · rintro ⟨p,hp⟩
    have B := makeBoard hs sg ch pr sf hp
    have hw := word_of_prefix hs sg pr (verify7 A ch)
    obtain ⟨thin,sub,no⟩ := forceTen B ch pr ha small (by rw [← hw.2 8 (by decide)];rfl)
      (by rw [← hw.2 10 (by decide)];rfl)
    refine ⟨sub,no,?_⟩
    by_cases ex : ∃ t, Delay.mem L t ∧ t%13=4
    · right
      obtain ⟨t,st,mt⟩ := ex
      have nt : t≠4 := by
        rintro rfl
        exact (show ∀ A ∈ choices7, 4 ∉ A by decide +kernel) A ch ((pr 4 (by decide)).mp st)
      have pos := ha.1
      refine ⟨t/13,by omega,?_⟩
      intro s
      rw [show 13*(t/13)+4=t by omega]
      constructor
      · intro ss
        by_cases u : s∈ten
        · exact .inl u
        by_cases v : s=13*a-4
        · exact .inr (.inl v)
        exact .inr (.inr (budget small ha sub (.inl rfl) ss st u (by simp [ten];omega)
          v (by omega)))
      rintro (h|rfl|rfl)
      · exact sub s h
      · exact ha.2.1
      exact st
    left
    intro t st
    exact (arithmetic ha.1 (sf t st)).mp ((expand hs sg ha sub).mp
      (locked B ha thin sub small fun s ss m => ex ⟨s,ss,m⟩) t st)
  rintro ⟨sub,_,clean|⟨b,hb,mix⟩⟩
  · have e := (expand hs sg ha sub).mpr fun t st =>
      (arithmetic ha.1 (sf t st)).mpr (clean t st)
    rw [e]
    exact ⟨_,Flip.pure ha.1⟩
  exact ⟨_,mixedPure ha.1 hb mix sg⟩

theorem exact {L : List Nat} {g A a p} (hs : Positive (Delay.mem L))
    (sg : IsSG (Delay.mem L) g) (ha : Nine (Delay.mem L) a) (ch : A ∈ choices7)
    (pr : Prefix (Delay.mem L) A) (sf : Avoids (Delay.mem L) [0,1,6,7,12])
    (small : L.length≤7) (pu : Pure g p) (lp : Least g p) :
    ((∀ t, Delay.mem L t → Fits a t) ∧ g=Flip.g a ∧ p=26*a) ∨
    ((∃ t, Delay.mem L t ∧ ¬Fits a t) ∧
      ∃ b, 0<b ∧ Mixed (Delay.mem L) a b ∧ p=13*(a+b)) := by
  obtain ⟨sub,_,h⟩ := (classify hs sg ha ch pr sf small).mp ⟨p,pu⟩
  have test : g=Flip.g a ↔ ∀ t, Delay.mem L t → Fits a t := by
    rw [expand hs sg ha sub]
    exact ⟨fun f t st => (arithmetic ha.1 (sf t st)).mp (f t st),
      fun f t st => (arithmetic ha.1 (sf t st)).mpr (f t st)⟩
  by_cases e : g=Flip.g a
  · refine .inl ⟨test.mp e,e,?_⟩
    rw [e] at lp
    have l := (Flip.spec ha.1).1
    exact Nat.le_antisymm (lp.2 _ l.1) (l.2 _ lp.1)
  have m := h.resolve_left (fun t => e (test.mpr t))
  obtain ⟨b,hb,mix⟩ := m
  refine .inr ⟨?_,b,hb,mix,(mixedExact ha.1 hb mix sg lp).2.2 e⟩
  apply Classical.byContradiction
  intro no
  exact e (test.mpr fun t st => Classical.byContradiction fun f => no ⟨t,st,f⟩)

theorem main :
    (∀ (L : List Nat) (g : Nat → Nat) (M p : Nat),
      Positive (Delay.mem L) → IsSG (Delay.mem L) g → L.length≤7 →
      (∀ s, Delay.mem L s → s≤M) → Pure (fun n => g n=0) 13 →
      Pure g p → Least g p → p≤max 13 (2*M+8)) ∧
    (∀ W k c, Hides W k c → 8≤k) ∧ (∀ W c, ¬Hides W 7 c) :=
  ⟨fun _ _ _ _ => bound,fun _ _ _ => eight,impossible⟩

end Seven
