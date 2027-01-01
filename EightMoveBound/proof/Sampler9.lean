import Zones
namespace Ninth.Sample
open Zones
set_option maxHeartbeats 3000000
noncomputable section

def atRef (a : Cut) := ev 1 1 a
def ordered (L : List Cut) (b : Cut) : Bool :=
  L.all fun a => if atRef b ≤ atRef a then below b a else
    L.all fun c => decide (atRef a < atRef c) || below c a

/-- Clamp comparisons at b. Only earlier cuts need to be ordered. -/
theorem sample {L : List Cut} {b : Cut} (test : ordered L b=true) (u v i : Nat)
    (hi : i<ev u v b) (pos : 0<atRef b) :
    ∃ j, j<atRef b ∧ ∀ a∈L, i<ev u v a ↔ j<atRef a := by
  have le (a) (m : a∈L) (h : ev u v a≤i) : atRef a<atRef b := by
    have z := List.all_eq_true.mp test a m
    by_cases w : atRef b ≤ atRef a
    · rw [ite_eq_left w] at z
      have t : ev u v b≤ev u v a := Zones.le z
      omega
    omega
  have pick (D : List Cut) (sub : D⊆L) :
      ∃ j, j<atRef b ∧ (j=0 ∨ ∃ a∈L, ev u v a≤i ∧ j=atRef a) ∧
        ∀ a∈D, ev u v a≤i → atRef a≤j := by
    induction D with
    | nil => exact ⟨0,pos,.inl rfl,by simp⟩
    | cons a t ih =>
      obtain ⟨j,h,r,l⟩ := ih (fun y m => sub (List.mem_cons_of_mem _ m))
      have m := sub List.mem_cons_self
      by_cases take : ev u v a≤i ∧ j<atRef a
      · refine ⟨atRef a,le a m take.1,.inr ⟨a,m,take.1,rfl⟩,?_⟩
        intro c cm u'
        rcases List.mem_cons.mp cm with rfl|k
        · omega
        have := l c k u';omega
      refine ⟨j,h,r,?_⟩
      intro c cm u'
      rcases List.mem_cons.mp cm with rfl|k
      · omega
      exact l c k u'
  obtain ⟨j,h,r,l⟩ := pick L (fun _ z => z)
  refine ⟨j,h,fun a m => ⟨?_,fun z => Nat.lt_of_not_ge fun w => Nat.not_le_of_lt z (l a m w)⟩⟩
  intro lt
  by_cases c : j<atRef a
  · exact c
  have bad (d) (md : d∈L) (small : ev u v d≤i) (k : j=atRef d) : False := by
    have z := List.all_eq_true.mp test d md
    rw [ite_eq_right (Nat.not_le_of_lt (le d md small))] at z
    have w := List.all_eq_true.mp z a m
    simp only [Bool.or_eq_true,decide_eq_true_eq] at w
    have t : ev u v a≤ev u v d := Zones.le (w.resolve_left (by omega))
    omega
  rcases r with e|⟨d,md,small,k⟩
  · have : atRef a=0 := by omega
    simp [atRef,ev] at this
    simp [ev,this] at lt
  exact False.elim (bad d md small k)

abbrev Strip := List (Cut × Nat)
def scan (u v i : Nat) (s : Strip) : Nat :=
  List.rec (motive:=fun _ => Nat) 1 (fun t _ y => if i<ev u v t.1 then t.2 else y) s

theorem empty (u v i) : scan u v i []=1 := rfl
theorem step (u v i) (b : Cut × Nat) (s : Strip) :
    scan u v i (b::s)=(if i<ev u v b.1 then b.2 else scan u v i s) := rfl


theorem nonzero {s : Strip} (good : ∀ t∈s, t.2≠0) (u v i) :
    scan u v i s≠0 := by
  induction s with
  | nil => simp [scan]
  | cons t s ih =>
    rw [step]
    split
    · exact good _ List.mem_cons_self
    exact ih (fun a h => good _ (List.mem_cons_of_mem _ h))

def cuts (s : Strip) (d : Cut) := d :: s.map (fun t => plus d t.1)

theorem scanEq {s : Strip} {i j u v : Nat} {d : Cut}
    (h : ∀ a ∈ cuts s d, i<ev u v a ↔ j<atRef a)
    (l : ev u v d≤i) :
    scan u v (i-ev u v d) s=scan 1 1 (j-atRef d) s := by
  have t := h d List.mem_cons_self
  induction s with
  | nil => rfl
  | cons b s ih =>
    have z := h (plus d b.1) (List.mem_cons_of_mem _ (by simp))
    unfold atRef at *
    rw [Zones.add,Zones.add] at z
    have e : i-ev u v d<ev u v b.1 ↔ j-ev 1 1 d<ev 1 1 b.1 := by omega
    simp only [step,e]
    split
    · rfl
    apply ih
    intro a m
    apply h
    simp only [cuts,List.map_cons,List.mem_cons] at m ⊢
    exact m.imp_right Or.inr

theorem backEq {s : Strip} {i j u v : Nat} {d : Cut}
    (h : ∀ a ∈ cuts s d, i<ev u v a ↔ j<atRef a) :
    (if ev u v d≤i then scan u v (i-ev u v d) s else 0) =
      (if atRef d≤j then scan 1 1 (j-atRef d) s else 0) := by
  have := h d List.mem_cons_self
  split
  next l => rw [ite_eq_left (by omega : atRef d≤j)];exact scanEq h l
  rw [ite_eq_right (by omega : ¬atRef d≤j)]

end
end Ninth.Sample
