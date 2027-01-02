import FourRoute
namespace PhaseCount
open PureGame PureGame.Rigidity Delay
set_option maxHeartbeats 2000000
variable {S : Nat → Prop} {g : Nat → Nat} {n m s v M i j p : Nat} {front : Bool}

def base (front : Bool) := if front then 6 else 7
def pairDigit (z x : Nat) := if z=0 then x-1 else if z=1 then 2+x/2 else 4+x
def start (i : Nat) := 13*i+12
def rowCode (g : Nat → Nat) (i : Nat) :=
  pairDigit (trit (g (start i))) (trit (g (start i+6)))

def permitted (front : Bool) (z x : Nat) :=
  z<3 ∧ x<3 ∧ (z=x → z=2 ∧ front=false)

theorem digitRange {z x : Nat} (h : permitted front z x) : pairDigit z x < base front := by
  unfold pairDigit base
  unfold permitted at h
  cases front with
  | false =>
    simp
    split <;> first | omega | split <;> omega
  | true =>
    have ne : z≠x := fun eq => Bool.noConfusion (h.2.2 eq).2
    simp
    split <;> first | omega | split <;> omega

theorem digitUnique {z x u y : Nat} (a : permitted front z x) (b : permitted front u y)
    (e : pairDigit z x=pairDigit u y) : z=u ∧ x=y := by
  unfold pairDigit at e
  unfold permitted at a b
  repeat' first | omega | split at e

theorem rowValid (D : PairGame S g M front) (i : Nat) :
    permitted front (trit (g (start i))) (trit (g (start i+6))) := by
  have ne : g (start i) ≠ g (start i+6) := by
    simpa using (D.sg (start i+6)).1 _ D.six (by omega)
  have a := D.active (n:=start i) (by unfold hot start;omega)
  have b := D.active (n:=start i+6) (by unfold hot start;omega)
  have high : 5 ≤ g (start i) → 5 ≤ g (start i+6) → front=false := by
    intro u v
    cases front with
    | false => rfl
    | true =>
      have e := D.twoValues (n:=start i+6) (by unfold hot start;omega)
        (by simp [side,start];omega) v D.six (by omega) (by unfold hot start;omega)
      rw [Nat.add_sub_cancel] at e
      omega
  unfold hue at a b
  unfold permitted trit
  constructor
  · split <;> first | omega | split <;> omega
  constructor
  · split <;> first | omega | split <;> omega
  intro h
  repeat' first | omega | split at h
  all_goals exact ⟨by split <;> first | omega | split <;> omega,high (by omega) (by omega)⟩

theorem recoverRow (D : PairGame S g M front) (e : rowCode g i=rowCode g j)
    (k : Nat) (lt : k<13) (active : hot (start i+k)) :
    trit (g (start i+k))=trit (g (start j+k)) := by
  have a := digitUnique (rowValid D i) (rowValid D j) e
  have alt : k=0 ∨ k=6 := by unfold hot start at active;omega
  rcases alt with rfl|rfl
  · exact a.1
  · exact a.2

theorem tailOfWords (D : PairGame S g M front) (lt : i<j)
    (same : ∀ k, k<(M+12)/13 → rowCode g (i+k)=rowCode g (j+k)) :
    Tail g (13*j-13*i) := by
  have seed (k : Nat) (u : k<M) (active : hot (start i+k)) :
      trit (g (start i+k))=trit (g (start j+k)) := by
    have e₁ : start (i+k/13)+k%13=start i+k := by unfold start;omega
    have e₂ : start (j+k/13)+k%13=start j+k := by unfold start;omega
    have e := recoverRow D (same (k/13) (by omega)) (k%13) (by omega) (by rwa [e₁])
    rwa [e₁,e₂] at e
  have all (k : Nat) (u : M≤k) : g (start i+k)=g (start j+k) := by
    induction k using Nat.strongRecOn with
    | ind k ih =>
      have reads (s) (t : S s) (a : hot (start i+k-s)) :
          trit (g (start i+k-s)) = trit (g (start j+k-s)) := by
        have := D.steps s t
        rw [show start i+k-s=start i+(k-s) by omega] at a ⊢
        rw [show start j+k-s=start j+(k-s) by omega]
        by_cases h : k-s<M
        · exact seed _ h a
        exact congrArg trit (ih _ (by omega) (by omega))
      have sameRes : (start i+k)%13=(start j+k)%13 := by unfold start;omega
      apply Nat.le_antisymm
      · apply Nat.le_of_not_lt
        exact D.nextNo sameRes.symm (by omega) (fun s t h => (reads s t h).symm)
      apply Nat.le_of_not_lt
      exact D.nextNo sameRes (by omega) (fun s t h => reads s t (by
        have := D.steps s t
        unfold hot at *
        omega))
  refine ⟨by omega,start i+M,?_⟩
  intro n u
  have last := all (n-start i) (by omega)
  rw [show start i+(n-start i)=n by omega,
    show start j+(n-start i)=n+(13*j-13*i) by unfold start at *;omega] at last
  exact last.symm

theorem stateBound (D : PairGame S g M front) (l : Least g p) :
    p ≤ 13 * (base front)^((M+12)/13) := by
  let L := (M+12)/13
  let f i k := rowCode g (i+k)
  have digit (i k : Nat) : f i k < base front := digitRange (rowValid D _)
  obtain ⟨a,b,lt,le,e⟩ := repeatCode ((base front)^L) (fun i => pack (base front) (f i) L)
    (fun i => packRange _ (digit i) _)
  have h := tailOfWords D lt (packRead _ _ (digit a) (digit b) e)
  exact Nat.le_trans (l.2 _ h) (by unfold L at le;omega)

end PhaseCount
