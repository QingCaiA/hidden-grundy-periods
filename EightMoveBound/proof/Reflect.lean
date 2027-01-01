import Spectrum

namespace Height13
open PureGame PureGame.Rigidity Delay

/-- Residues of rank zero are known to repeat. An uphill edge can be
    treated by induction, a remaining edge must have a complementary move. -/
def Mirror (S : Nat → Prop) (q s : Nat) :=
  ∃ t, S t ∧ (s+t=q ∨ q+t=s)

theorem reflect_order {S g p a q M} (sg : IsSG S g) (pos : 0<p) (tail : From g p a)
    (bound : ∀ s, S s → s≤M) (hq : 0<q) (R : Nat → Nat) (periodic : ∀ n, R (n+q)=R n)
    (ground : ∀ n, a≤n → R n=0 → g (n+q)=g n)
    (edges : ∀ n s, S s → R (n+s)≠0 → R n < R (n+s) ∨ Mirror S q s) :
    From g q a := by
  have rank (n k : Nat) : R (n+q*k)=R n := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ,← Nat.add_assoc,periodic,ih]
  have claim (r : Nat) : ∀ n, a≤n → R n=r → g (n+q)=g n := by
    induction r using Nat.strongRecOn with
    | ind r ih =>
      by_cases z : r=0
      · exact fun n hn e => ground n hn (e.trans z)
      have down (n : Nat) (hn : a≤n) (en : R n=r) : g (n+q) ≤ g n := by
        apply Nat.le_of_not_lt
        intro lt
        let y := n+p*(q*M)
        have large : M≤p*(q*M) :=
          Nat.le_trans (Nat.le_mul_of_pos_left M hq) (Nat.le_mul_of_pos_left _ pos)
        have vy : a+M≤y := by unfold y;omega
        have sy : R y=r := by
          unfold y
          rw [← Nat.mul_assoc,Nat.mul_comm p q,Nat.mul_assoc,rank,en]
        have ly : g y < g (y+q) := by
          unfold y
          rw [Nat.add_right_comm n _ q,times tail _ _ hn,times tail _ _ (by omega)]
          exact lt
        obtain ⟨s,hs,_,eq⟩ := (sg (y+q)).2 _ ly
        have := bound s hs
        rw [show y+q-s=y-s+q by omega] at eq
        rcases edges (y-s) s hs (by rw [Nat.sub_add_cancel (by omega),sy]; exact z) with l|m
        · rw [Nat.sub_add_cancel (by omega),sy] at l
          rw [ih _ l _ (by omega) rfl] at eq
          exact (sg y).1 s hs (by omega) eq
        · obtain ⟨t,ht,e|e⟩ := m
          · exact along sg ht (show y+t=y-s+q by omega) eq.symm
          · exact along sg ht (show y-s+q+t=y by omega) eq
      intro n hn en
      have chain (k : Nat) : g (n+q*(k+1))≤g (n+q) := by
        induction k with
        | zero => simp
        | succ k ih =>
          rw [Nat.mul_succ q (k+1),← Nat.add_assoc]
          exact Nat.le_trans (down _ (by omega) ((rank n _).trans en)) ih
      have d := Nat.lt_or_eq_of_le (down n hn en)
      rcases d with d|d
      · have l := chain (p-1)
        rw [Nat.sub_add_cancel pos,Nat.mul_comm,times tail _ _ hn] at l
        omega
      exact d
  exact fun n hn => claim _ n hn rfl

end Height13
