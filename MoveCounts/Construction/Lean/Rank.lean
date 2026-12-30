import BinaryCut

/-! A stabilization version of the reflection argument. No period of g
    is an input. Paired moves need not be bounded. -/
namespace Rank
open R16

def mirror (S : Rule) (q s : Nat) := ∃ t, S t ∧ (s+t=q ∨ q+t=s)

private theorem settle (f : Nat → Nat) (a : Nat)
    (down : ∀ k, a≤k → f (k+1) ≤ f k) :
    ∃ b, ∀ k, b≤k → f (k+1) = f k := by
  have find (t : Nat) (i : Nat) (hi : a≤i) (eq : f i=t) :
      ∃ j, a≤j ∧ ∀ k, a≤k → f j ≤ f k := by
    induction t using Nat.strongRecOn generalizing i with
    | ind t ih =>
      by_cases h : ∃ j, a≤j ∧ f j<t
      · obtain ⟨j,hj,lt⟩ := h
        exact ih (f j) lt j hj rfl
      exact ⟨i,hi,fun k hk => Nat.le_of_not_lt (fun lt => h ⟨k,hk,by omega⟩)⟩
  obtain ⟨j,hj,minimal⟩ := find _ a (Nat.le_refl _) rfl
  have eq (k : Nat) (hk : j≤k) : f k=f j := by
    induction k with
    | zero => rw [show j=0 by omega]
    | succ k ih =>
      by_cases h : j=k+1
      · rw [h]
      have := down k (by omega)
      have := ih (by omega)
      have := minimal (k+1) (by omega)
      omega
  exact ⟨j,fun k hk => (eq (k+1) (by omega)).trans (eq k hk).symm⟩

private theorem uniform {P : Nat → Nat → Prop} (q : Nat)
    (h : ∀ j, j<q → ∃ a, ∀ i, a≤i → P j i) :
    ∃ a, ∀ j, j<q → ∀ i, a≤i → P j i := by
  induction q with
  | zero => exact ⟨0,by omega⟩
  | succ q ih =>
    obtain ⟨a,h1⟩ := ih (fun j hj => h j (by omega))
    obtain ⟨b,h2⟩ := h q (by omega)
    refine ⟨max a b,?_⟩
    intro j hj i hi
    by_cases e : j=q
    · subst j; exact h2 _ (by omega)
    exact h1 j (by omega) i (by omega)

theorem stabilize {S : Rule} {g R : Nat → Nat} {q M A : Nat}
    (sg : SG S g) (hq : 0<q) (per : ∀ n, R (n+q)=R n)
    (ground : ∀ n, A≤n → R n=0 → g (n+q)=g n)
    (edges : ∀ j s, S s → R (j+s)≠0 →
      (s≤M ∧ R j<R (j+s)) ∨ mirror S q s ∨
        (∀ y, y+q=j+s → g j≠g y)) : Tail g q := by
  have ranks (j k : Nat) : R (j+q*k)=R j := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ,←Nat.add_assoc,per,ih]
  have tower (r : Nat) : ∃ a, ∀ n, a≤n → R n≤r → g (n+q)=g n := by
    induction r with
    | zero => exact ⟨A,fun n hn rn => ground n hn (by omega)⟩
    | succ r ih =>
      obtain ⟨a,lower⟩ := ih
      have down (y : Nat) (hy : a+M≤y) (ry : R y≤r+1) : g (y+q)≤g y := by
        by_cases z : R y=0
        · exact Nat.le_of_eq (lower y (by omega) (by omega))
        apply Nat.le_of_not_lt
        intro up
        obtain ⟨s,j,hs,e,v⟩ := (sg _).2 _ up
        have key : R (j+s)=R y := by rw [Nat.add_comm j, e, per]
        rcases edges j s hs (by rwa [key]) with ⟨sm,lt⟩|⟨t,ht,w|w⟩|no
        · have h := lower (y-s) (by omega) (by
            rw [← per,show y-s+q=j by omega];omega)
          rw [show j=y-s+q by omega,h] at v
          exact (sg y).1 ⟨s,y-s,hs,by omega,v⟩
        · exact (sg j).1 ⟨t,y,ht,by omega,v.symm⟩
        · exact (sg y).1 ⟨t,j,ht,by omega,v⟩
        · exact no y (by omega) v
      let test := fun j k : Nat => R j≤r+1 → g (j+q*k+q)=g (j+q*k)
      have times (j : Nat) (_ : j<q) : ∃ b, ∀ k, b≤k → test j k := by
        by_cases z : R j≤r+1
        · have t := settle (fun k => g (j+q*k)) (a+M) (by
            intro k hk
            rw [Nat.mul_succ,←Nat.add_assoc]
            exact down _ (by have := Nat.le_mul_of_pos_left k hq;omega)
              (by rw [ranks]; exact z))
          obtain ⟨b,hb⟩ := t
          refine ⟨b,?_⟩
          intro k hk _
          have h := hb _ hk
          rwa [Nat.mul_succ,←Nat.add_assoc] at h
        exact ⟨0,fun _ _ u => (z u).elim⟩
      obtain ⟨b,hb⟩ := uniform q times
      refine ⟨b*q,?_⟩
      intro n hn rn
      have t := hb (n%q) (Nat.mod_lt _ hq) (n/q) ((Nat.le_div_iff_mul_le hq).mpr hn)
      have x := ranks (n%q) (n/q)
      rw [Nat.mod_add_div] at x
      unfold test at t
      rw [Nat.mod_add_div] at t
      exact t (by omega)
  have times (j : Nat) (_ : j<q) : ∃ b, ∀ k, b≤k → g (j+q*k+q)=g (j+q*k) := by
    obtain ⟨a,h⟩ := tower (R j)
    exact ⟨a,fun k hk => h _ (by have := Nat.le_mul_of_pos_left k hq;omega)
      (by rw [ranks];exact Nat.le_refl _)⟩
  obtain ⟨b,hb⟩ := uniform q times
  refine ⟨b*q,hq,?_⟩
  intro n hn
  have t := hb (n%q) (Nat.mod_lt _ hq) (n/q) ((Nat.le_div_iff_mul_le hq).mpr hn)
  rwa [Nat.mod_add_div] at t

/-- Once stabilization is known, return to any already valid start,
    regardless of the size of the original period. -/
theorem same_start {S : Rule} {g R : Nat → Nat} {q M A d N : Nat}
    (sg : SG S g) (hq : 0<q) (per : ∀ n, R (n+q)=R n)
    (ground : ∀ n, A≤n → R n=0 → g (n+q)=g n)
    (edges : ∀ j s, S s → R (j+s)≠0 →
      (s≤M ∧ R j<R (j+s)) ∨ mirror S q s ∨
        (∀ y, y+q=j+s → g j≠g y)) (hd : Rep g d N) : Rep g q N := by
  obtain ⟨_,h⟩ := stabilize sg hq per ground edges
  exact BinaryCut.earlier hd h

end Rank
