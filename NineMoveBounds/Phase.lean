import PureGame.Basic

/-! Distinct phases and the number of autonomous states, with no externally
supplied clock. This applies to arbitrary words, in particular the full SG word. -/
namespace PhaseCount
open PureGame
variable {α β : Type} {g : Nat → α} {p i j n : Nat}

theorem mapDistinct (f : Nat → β) (X : List Nat) (h : X.Nodup)
    (sep : ∀ i ∈ X, ∀ j ∈ X, f i=f j → i=j) : (X.map f).Nodup := by
  induction X with
  | nil => simp
  | cons i X ih =>
    obtain ⟨no,nd⟩ := List.nodup_cons.mp h
    apply List.nodup_cons.mpr
    constructor
    · intro m
      obtain ⟨j,hj,e⟩ := List.mem_map.mp m
      exact no ((sep j (List.mem_cons_of_mem _ hj) i List.mem_cons_self e) ▸ hj)
    exact ih nd (fun a ha b hb => sep _ (List.mem_cons_of_mem _ ha) _ (List.mem_cons_of_mem _ hb))

structure Machine (α β : Type) where
  run : Nat → β
  next : β → β
  output : β → α
  step : ∀ i, run (i+1) = next (run i)

def Generates (A : Machine α β) (g : Nat → α) := ∀ i, A.output (A.run i)=g i

theorem mergeTail {A : Machine α β} (h : Generates A g) (lt : i<j)
    (e : A.run i=A.run j) : Tail g (j-i) := by
  have future (k : Nat) : A.run (i+k) = A.run (j+k) := by
    induction k with
    | zero => exact e
    | succ k ih => rw [← Nat.add_assoc,← Nat.add_assoc,A.step,A.step,ih]
  refine ⟨by omega,i,?_⟩
  intro m u
  rw [← h,← h,show m+(j-i)=j+(m-i) by omega,← future,show i+(m-i)=m by omega]

theorem phase (l : Least g p) {A : Machine α β} (h : Generates A g)
    (a : i<p) (b : j<p) (e : A.run i=A.run j) : i=j := by
  rcases Nat.lt_trichotomy i j with v|v|v
  · have := l.2 _ (mergeTail h v e)
    omega
  · exact v
  have := l.2 _ (mergeTail h v e.symm)
  omega

theorem lower (l : Least g p) {A : Machine α β} (h : Generates A g)
    (states : List β) (covers : ∀ n, A.run n ∈ states) : p ≤ states.length := by
  have nd := mapDistinct A.run (List.range p) List.nodup_range
    (fun _ a _ b => phase l h (List.mem_range.mp a) (List.mem_range.mp b))
  have z := nd.length_le_of_subset (l₂:=states) (by
    intro y m
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp m
    exact covers k)
  simpa using z

theorem cycleMod (h : Pure g p) (n : Nat) : g (n%p) = g n := by
  have shift (k) : g (n%p+p*k) = g (n%p) := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ,← Nat.add_assoc,h.2];exact ih
  simpa only [Nat.mod_add_div] using (shift (n/p)).symm

theorem exact (h : Pure g p) (l : Least g p) (n : Nat) :
    (∃ (A : Machine α Nat) (states : List Nat), Generates A g ∧
      (∀ i, A.run i ∈ states) ∧ states.length ≤ n) ↔ p ≤ n := by
  constructor
  · rintro ⟨A,states,out,covers,k⟩
    exact Nat.le_trans (lower l out states covers) k
  intro k
  let A : Machine α Nat := ⟨fun i => i%p,fun i => (i+1)%p,g,
    fun i => (Nat.mod_add_mod i p 1).symm⟩
  exact ⟨A,List.range p,cycleMod h,fun i => List.mem_range.mpr (Nat.mod_lt i h.1),
    by simpa using k⟩

end PhaseCount
