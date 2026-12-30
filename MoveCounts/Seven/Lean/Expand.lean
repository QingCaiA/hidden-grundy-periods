import Bound

namespace Seven
open PureGame PureGame.Rigidity Delay

/-- A finite test for preserving the alternating word, even if t is large. -/
def Clean (a t : Nat) : Prop :=
  ∀ x, x<26*a → Flip.g a x ≠ Flip.g a (x+t)

theorem expand {S g a} (hs : Positive S) (sg : IsSG S g)
    (ha : Nine S a) (sub : ∀ x ∈ ten, S x) :
    g=Flip.g a ↔ ∀ t, S t → Clean a t := by
  constructor
  · rintro rfl t st x _
    exact along sg st rfl
  intro h
  apply unique hs sg
  intro n
  constructor
  · intro t st le
    have f := Flip.pure ha.1
    have p := h t st ((n-t)%(26*a)) (Nat.mod_lt _ f.1)
    rw [← pure_mod f ((n-t)%(26*a)+t),Nat.mod_add_mod,Nat.sub_add_cancel le,
      pure_mod f,pure_mod f] at p
    exact p
  intro v hv
  obtain ⟨s,ss,sn,e⟩ := (Flip.mex ha.1 n).2 _ hv
  refine ⟨s,?_,sn,e⟩
  rcases ss with u|rfl
  · exact sub _ u
  exact ha.2.1

theorem criterion {L : List Nat} {g A a} (hs : Positive (Delay.mem L))
    (sg : IsSG (Delay.mem L) g) (ha : Nine (Delay.mem L) a) (ch : A ∈ choices7)
    (pr : Prefix (Delay.mem L) A) (sf : Avoids (Delay.mem L) [0,1,6,7,12])
    (small : L.length≤7) (no4 : ∀ t, Delay.mem L t → t%13≠4) :
    (∃ p, Pure g p) ↔ ((∀ s ∈ ten, Delay.mem L s) ∧ ∀ t, Delay.mem L t → Clean a t) := by
  constructor
  · rintro ⟨p,hp⟩
    have B := makeBoard hs sg ch pr sf hp
    have hw := word_of_prefix hs sg pr (verify7 A ch)
    obtain ⟨thin,sub,_⟩ := forceTen B ch pr ha small (by rw [← hw.2 8 (by decide)];rfl)
      (by rw [← hw.2 10 (by decide)];rfl)
    exact ⟨sub,(expand hs sg ha sub).mp (locked B ha thin sub small no4)⟩
  rintro ⟨sub,h⟩
  rw [(expand hs sg ha sub).mpr h]
  exact ⟨_,Flip.pure ha.1⟩

theorem add16 (a n : Nat) : Flip.g a n ≠ Flip.g a (n+16) := by
  have cert : ∀ u : Fin 3, u.val≠0 → ∀ v : Fin 3, v.val≠0 →
      ∀ r : Fin 13, Flip.V u.val r.val ≠ Flip.V v.val ((r.val+3)%13) := by decide +kernel
  have range (i : Nat) : label Flip.w a i<3 ∧ label Flip.w a i≠0 := by
    unfold label Flip.w
    split <;> decide
  unfold Flip.g eval
  rw [show (n+16)%13=(n%13+3)%13 by omega]
  exact cert ⟨_,(range (n/13)).1⟩ (range _).2 ⟨_,(range ((n+16)/13)).1⟩
    (range _).2 ⟨n%13,by omega⟩

/-- Equality with seven distinct moves and the true maximum. -/
theorem sharp7 {a : Nat} (ha : 2≤a) : let M := 13*a-4
    let L := 16 :: M :: ten
    L.Nodup ∧ L.length=7 ∧ M ∈ L ∧ (∀ s ∈ L, 0<s ∧ s≤M) ∧
    IsSG (Delay.mem L) (Flip.g a) ∧ (∀ n, Flip.g a n ≤ 4) ∧
    (∀ n, Flip.g a n=0 ↔ n%13=0 ∨ n%13=1 ∨ n%13=7) ∧
    Pure (fun n => Flip.g a n=0) 13 ∧ Least (fun n => Flip.g a n=0) 13 ∧
    Spec (Flip.g a) (2*M+8) 0 := by
  obtain ⟨nd,_,m,bd,sg,rest⟩ := Delay.sharp ha
  dsimp only
  refine ⟨List.nodup_cons.mpr ⟨by simp [ten];omega,nd⟩,rfl,
    List.mem_cons_of_mem _ m,?_,?_,rest⟩
  · intro s sm
    rcases List.mem_cons.mp sm with rfl|h
    · omega
    exact bd s h
  intro n
  constructor
  · intro s ss le
    rcases List.mem_cons.mp ss with rfl|h
    · have e := add16 a (n-16)
      rwa [Nat.sub_add_cancel le] at e
    exact (sg n).1 _ h le
  intro v hv
  obtain ⟨s,ss,sn,e⟩ := (sg n).2 _ hv
  exact ⟨s,List.mem_cons_of_mem _ ss,sn,e⟩

end Seven
