import Result
import PeriodCert

namespace Ninth
open PureGame Delay

variable {S : Nat → Prop} {g : Nat → Nat} {p q : Nat}
set_option maxHeartbeats 1800000

/-- The values off two shores are already known to repeat. -/
structure Shores (S : Nat → Prop) (g : Nat → Nat) (q : Nat) (L R : Nat → Prop) : Prop where
  pos : Positive S
  sg : IsSG S g
  cycle : ∃ p, Pure g p
  active : ∀ i, g (i+q) ≠ g i → L i ∨ R i
  shift : ∀ i, L (i+q) ↔ L i
  shiftR : ∀ i, R (i+q) ↔ R i
  lr : ∀ i s, S s → L (i+s) → L i ∨ R i → R i
  rl : ∀ i s, S s → R (i+s) → L i ∨ R i → L i

/-- A contact uses a move absent at i and present at i+q. -/
def Clear (S : Nat → Prop) (g : Nat → Nat) (q : Nat) (L R : Nat → Prop) :=
  ∀ i s, L i → S s → i<s → s≤i+q → R (i+q-s) → g (i+q-s)≠g i

variable {L R : Nat → Prop}

theorem circulation (cycle : ∃ p, Pure g p) (shift : ∀ i, L (i+q) ↔ L i)
    {v} (fw : ∀ i, L i → g i=v → g (i+q)=v) (i) (h : L i) (u : g (i+q)=v) : g i=v := by
  obtain ⟨p,pu⟩ := cycle
  have a (j : Nat) : L (i+q*(j+1)) ∧ g (i+q*(j+1))=v := by
    induction j with
    | zero => simpa using And.intro ((shift i).mpr h) u
    | succ j ih =>
      rw [Nat.mul_succ q (j+1),←Nat.add_assoc]
      exact ⟨(shift _).mpr ih.1,fw _ ih.1 ih.2⟩
  have e := (a (p-1)).2
  rwa [Nat.sub_add_cancel pu.1,Nat.mul_comm q p,
    times (show From g p 0 from fun n _ => pu.2 n) q i (by omega)] at e

theorem reverseFlow (cycle : ∃ p, Pure g p) (shift : ∀ i, L (i+q) ↔ L i)
    {v} (bw : ∀ i, L i → g (i+q)=v → g i=v) (i) (h : L i) (u : g i=v) : g (i+q)=v := by
  obtain ⟨p,pu⟩ := cycle
  have a (j : Nat) : L (i+q*j) := by
    induction j with
    | zero => simpa using h
    | succ j ih =>
      rw [Nat.mul_succ,←Nat.add_assoc]
      exact (shift _).mpr ih
  have b (j : Nat) (e : g (i+q*(j+1))=v) : g (i+q)=v := by
    induction j with
    | zero => simpa using e
    | succ j ih =>
      rw [Nat.mul_succ q (j+1),←Nat.add_assoc] at e
      exact ih (bw _ (a _) e)
  apply b (p-1)
  rwa [Nat.sub_add_cancel pu.1,Nat.mul_comm q p,
    times (show From g p 0 from fun n _ => pu.2 n) q i (by omega)]

theorem Shores.flip (H : Shores S g q L R) : Shores S g q R L :=
  ⟨H.pos,H.sg,H.cycle,fun i h => (H.active i h).symm,H.shiftR,H.shift,
    fun i s m k u => H.rl i s m k u.symm,fun i s m k u => H.lr i s m k u.symm⟩

theorem Shores.equality (H : Shores S g q L R) (c : Clear S g q L R) :
    ∀ i, g (i+q)=g i := by
  have layer (v : Nat) : ∀ i, g i=v ↔ g (i+q)=v := by
    induction v using Nat.strongRecOn with
    | ind v ih =>
      have rise (i) (e : g i=v) (ne : g (i+q)≠v) : v<g (i+q) := by
        by_cases lo : g (i+q)<v
        · have := (ih _ lo i).mpr rfl;omega
        omega
      have fall (i) (e : g (i+q)=v) (ne : g i≠v) : v<g i := by
        by_cases lo : g i<v
        · have := (ih _ lo i).mp rfl;omega
        omega
      have down (i) (r : R i) (e : g (i+q)=v) (ne : g i≠v) :
          ∃ j, j<i ∧ L j ∧ g j=v ∧ g (j+q)≠v := by
        obtain ⟨s,m,b,a⟩ := (H.sg i).2 _ (fall i e ne)
        have w : g (i-s+q)≠v := by
          rw [show i-s+q=i+q-s by omega,←e]
          exact (H.sg _).1 _ m (by omega)
        have u := H.active (i-s) (by omega)
        have := H.pos _ m
        exact ⟨i-s,by omega,H.rl _ _ m (by rwa [Nat.sub_add_cancel b]) u,a,w⟩
      have up (i) : L i → g i=v → g (i+q)=v := by
        induction i using Nat.strongRecOn with
        | ind i prev =>
          intro l e
          by_cases z : g (i+q)=v
          · exact z
          obtain ⟨s,m,b,a⟩ := (H.sg _).2 _ (rise i e z)
          have ac : L (i+q-s) ∨ R (i+q-s) := by
            by_cases t : g (i+q-s+q)=g (i+q-s)
            · by_cases h : L (i+q-s) ∨ R (i+q-s)
              · exact h
              have : g (i+q-s) ≠ g i := by
                obtain ⟨p,pu⟩ := H.cycle
                have rep (j) : g (i+q-s+q*j)=g (i+q-s) := by
                  induction j with
                  | zero => simp
                  | succ j k =>
                    rw [Nat.mul_succ,←Nat.add_assoc]
                    have no : ¬ (L (i+q-s+q*j) ∨ R (i+q-s+q*j)) := by
                      clear k
                      induction j with
                      | zero => simpa using h
                      | succ j ih' =>
                        rw [Nat.mul_succ,←Nat.add_assoc,H.shift,H.shiftR]
                        exact ih'
                    exact (Classical.byContradiction fun d => no (H.active _ d) :
                      g (i+q-s+q*j+q)=g (i+q-s+q*j)).trans k
                have w := along H.sg m (show i+q-s+q*(p-1)+s=i+p*q by
                  have := Nat.le_mul_of_pos_right q pu.1
                  rw [Nat.mul_sub,Nat.mul_one,Nat.mul_comm p q];omega)
                rwa [rep,times (show From g p 0 from fun n _ => pu.2 n) q i (by omega)] at w
              omega
            exact H.active _ t
          have r := H.lr _ _ m (by rw [Nat.sub_add_cancel b];exact (H.shift i).mpr l) ac
          by_cases sm : i<s
          · exact False.elim (c _ _ l m sm b r (a.trans e.symm))
          have le : s≤i := by omega
          rw [show i+q-s=i-s+q by omega] at r a
          obtain ⟨j,k,l',f,d⟩ := down (i-s) ((H.shiftR _).mp r) a
            (e ▸ (H.sg _).1 s m le : g (i-s)≠v)
          exact False.elim (d (prev j (by omega) l' f))
      have back (i) (r : R i) (e : g (i+q)=v) : g i=v := by
        by_cases z : g i=v
        · exact z
        obtain ⟨j,_,l,f,d⟩ := down i r e z
        exact False.elim (d (up j l f))
      intro i
      by_cases z : g (i+q)=g i
      · rw [z]
      rcases H.active i z with l|r
      · exact ⟨up i l,circulation H.cycle H.shift up i l⟩
      exact ⟨reverseFlow H.cycle H.shiftR back i r,back i r⟩
  intro i
  exact (layer (g i) i).mp rfl

theorem Shores.test (H : Shores S g q L R) (hq : 0<q) :
    Pure g q ↔ Clear S g q L R := by
  refine ⟨fun pu i s _ m _ le _ => ?_,fun c => ⟨hq,H.equality c⟩⟩
  rw [←pu.2 i]
  exact (H.sg _).1 s m le

end Ninth
