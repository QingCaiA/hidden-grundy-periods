import Onset
import Counter.Extension

namespace Hidden
open PureGame

def memOf (S : List Nat) (t : Nat) := t ∈ S
def lost (S : List Nat) (i : Nat) := Counter.loss S i = true

theorem hits (S : List Nat) (f : Nat → Bool) (i : Nat) :
    Counter.Hit S f i ↔ Hit (memOf S) (fun j => f j = true) i := by
  constructor
  · rintro ⟨k,s,h,rfl,e⟩
    exact ⟨s,h,by omega,by simpa only [Nat.add_sub_cancel] using e⟩
  · rintro ⟨s,h,le,e⟩
    exact ⟨i-s,s,h,by omega,e⟩

theorem rules_iff (S : List Nat) (f : Nat → Bool) :
    Counter.Rules S f ↔ IsLoss (memOf S) (fun i => f i = true) := by
  unfold Counter.Rules IsLoss
  simp only [hits]

theorem plays {S : List Nat} (hs : Positive (memOf S)) : IsLoss (memOf S) (lost S) :=
  (rules_iff _ _).mp (Counter.plays hs)

theorem bridge {S : List Nat} (hs : Positive (memOf S)) (i : Nat) :
    Counter.loss S i = true ↔ losing (memOf S) i := by
  classical
  have other : Counter.Rules S (fun j => decide (losing (memOf S) j)) := by
    rw [rules_iff]
    simp only [decide_eq_true_eq]
    exact losing_spec hs
  rw [Counter.unique hs (Counter.plays hs) other, decide_eq_true_eq]

theorem zero {S : List Nat} (hs : Positive (memOf S)) : Counter.loss S 0 = true := by
  apply (Counter.plays hs 0).mpr
  rintro ⟨k,s,h,e,_⟩
  have := hs s h
  omega

def short : List Nat := [2,3,5,8,10]
def code (t : Nat) := 13*t-4
def liftList (S : List Nat) := S.map code ++ short
noncomputable def encodeList (S : List Nat) := game (memOf S) (lost S) 1

theorem mem_lift (S : List Nat) : memOf (liftList S) = liftMoves (memOf S) := by
  funext s
  apply propext
  simp only [memOf,liftList,short,List.mem_append,List.mem_map,List.mem_cons,List.not_mem_nil,
    or_false,liftMoves,code]
  grind

theorem lift_sg {S : List Nat} (ht : Starts (memOf S) 1) :
    IsSG (memOf (liftList S)) (encodeList S) := by
  rw [mem_lift]
  exact transfer ht (plays ht.1)

theorem starts {n : Nat} (hn : 2 ≤ n) : Starts (Counter.source n) 1 :=
  ⟨Counter.positive hn, List.mem_cons_of_mem _ List.mem_cons_self, Counter.positive hn⟩

theorem two (n : Nat) : Counter.source n 2 :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)

theorem source_period {n : Nat} (hn : 2 ≤ n) :
    Pure (Counter.losses n) (Counter.period n) ∧
    ∀ d, Tail (Counter.losses n) d → Counter.period n ∣ d := by
  obtain ⟨pos,e,minimal⟩ := Counter.outcome hn
  refine ⟨⟨pos,fun i => congrArg (fun b => b = true) (e i)⟩,?_⟩
  rintro d ⟨_,N,h⟩
  exact minimal d ⟨N,fun i hi => Bool.eq_iff_iff.mpr (Iff.of_eq (h i hi))⟩

theorem no_pure {n : Nat} (hn : 2 ≤ n) : ¬ ∃ p, Pure (encodeList (Counter.moves n)) p := by
  intro h
  have odd := (pure_lift (starts hn) (plays (starts hn).1)).mp h
  exact absurd (odd 2 (two n)) (by decide)

def fixed := liftList Counter.base
def family (n : Nat) := (2496*n-1564) :: fixed
noncomputable def values (n : Nat) := encodeList (Counter.moves n)
def cycle (n : Nat) := 2496*n*2^n

theorem fixed_spec : fixed.Nodup ∧ fixed.length = 38 ∧ 2479 ∈ fixed ∧
    ∀ s ∈ fixed, 0 < s ∧ s ≤ 2479 := by decide +kernel

theorem family_eq {n : Nat} (hn : 2 ≤ n) : family n = liftList (Counter.moves n) := by
  have eq : 2496*n-1564 = code (Counter.extra n) := by
    unfold code Counter.extra Counter.q Counter.offset
    omega
  rw [family,eq]
  rfl

theorem family_spec {n : Nat} (hn : 2 ≤ n) :
    (family n).Nodup ∧ (family n).length = 39 ∧ 2496*n-1564 ∈ family n ∧
      (∀ s ∈ fixed, s < 2496*n-1564) ∧
      (∀ s ∈ family n, 0 < s ∧ s ≤ 2496*n-1564) := by
  obtain ⟨nd,len,_,b⟩ := fixed_spec
  have lt (s) (h : s ∈ fixed) : s < 2496*n-1564 := by have := b s h; omega
  refine ⟨List.nodup_cons.mpr ⟨fun h => Nat.lt_irrefl _ (lt _ h),nd⟩,
    by rw [family,List.length_cons,len],List.mem_cons_self,lt,?_⟩
  intro s hs
  change s ∈ (2496*n-1564) :: fixed at hs
  rcases List.mem_cons.mp hs with eq|h
  · omega
  · have := b s h
    omega

theorem family_sg {n : Nat} (hn : 2 ≤ n) : IsSG (memOf (family n)) (values n) := by
  rw [family_eq hn]
  exact lift_sg (starts hn)

theorem cycle_eq (n : Nat) : cycle n = 13 * Counter.period n := by
  unfold cycle Counter.period Counter.q
  rw [← Nat.mul_assoc, ← Nat.mul_assoc]

theorem from_multiple {α : Sort u} {f : Nat → α} {p d : Nat} (h : Pure f p)
    (hd : 0 < d) (he : p ∣ d) : Pure f d := by
  refine ⟨hd,?_⟩
  obtain ⟨k,rfl⟩ := he
  intro i
  clear hd
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ,← Nat.add_assoc,h.2,ih]

/-- Exact pairs (period, start), without minimizing one before the other. -/
theorem schedule {n : Nat} (hn : 2 ≤ n) (p N : Nat) :
    FromAt (values n) p N ↔ 0 < p ∧ cycle n ∣ p ∧ 9 ≤ N := by
  obtain ⟨src,div⟩ := source_period hn
  rw [show values n = game (Counter.source n) (Counter.losses n) 1 from rfl,
    cutoff (starts hn) (two n) (show IsLoss _ (Counter.losses n) from plays (starts hn).1),cycle_eq]
  constructor
  · rintro ⟨d,rfl,hN,hd,e⟩
    exact ⟨by omega, Nat.mul_dvd_mul_left 13 (div d ⟨hd,_,e⟩),hN⟩
  · rintro ⟨pos,⟨k,rfl⟩,hN⟩
    rw [Nat.mul_assoc] at pos ⊢
    have he := from_multiple src (d:=Counter.period n*k) (by omega) (Nat.dvd_mul_right _ _)
    exact ⟨_,rfl,hN,he.1,fun i _ => he.2 i⟩

theorem least_sg {n : Nat} (hn : 2 ≤ n) : Least (values n) (cycle n) := by
  have pos : 0 < cycle n := by
    rw [cycle_eq]
    exact Nat.mul_pos (by decide) (Counter.outcome hn).1
  have e := (schedule hn (cycle n) 9).mpr ⟨pos,Nat.dvd_refl _,Nat.le_refl _⟩
  refine ⟨⟨pos,9,e.2⟩,?_⟩
  rintro p ⟨hp,N,h⟩
  exact Nat.le_of_dvd hp ((schedule hn p N).mp ⟨hp,h⟩).2.1

theorem attains {n : Nat} (hn : 2 ≤ n) : values n 34 = 6 := by
  have hp : IsLoss (Counter.source n) (Counter.losses n) := plays (starts hn).1
  have no : ¬ Counter.losses n 1 :=
    fun h => (hp 1).mp h ⟨1,(starts hn).2.1,by decide,zero (starts hn).1⟩
  have e := bit_cell (starts hn) (two n) hp 1 8 (by decide)
  rw [digit,ite_eq_right no] at e
  exact e

end Hidden
