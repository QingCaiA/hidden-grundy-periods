import TwinPeriod

/-! Prefix certificate for the new n=2 game. Finite data are checked
    against the proved formula, then by the Counter.Inverse proof scheme. -/
namespace Twin.Inverse
open Counter

def bitmap : Nat := 0x2000400002800401500002000000400004001100000a001000400008002001000010004400002800401100002000000400004800120000a001000400008002001000012000400002800401500002000000400004800100000a001001400008002001000010004400002800401100002000000400004000140000a0010014000080020010000120004000028004015

def rows : List Nat := [1, 6, 12, 16, 17, 23, 24, 25, 39, 42, 48, 52, 62, 63, 75, 83, 86, 91, 98, 100, 111, 113, 119, 175, 217, 235, 243, 263, 270, 287, 503, 799, 985]

def options : Nat → List Nat
  | 1 => [1]
  | 6 => [6]
  | 12 => [8]
  | 16 => [16]
  | 17 => [17]
  | 23 => [9]
  | 24 => [22, 24]
  | 25 => [11]
  | 39 => [37]
  | 42 => [28, 42]
  | 48 => [44]
  | 52 => [52]
  | 62 => [58]
  | 63 => [49]
  | 75 => [7]
  | 83 => [56, 79]
  | 86 => [57]
  | 91 => [26, 77, 89]
  | 98 => [30]
  | 100 => [32]
  | 111 => [43]
  | 113 => [45]
  | 119 => [31, 92]
  | 175 => [110, 125]
  | 217 => [56, 102, 129, 190, 213, 215]
  | 235 => [53, 231]
  | 243 => [128, 142]
  | 263 => [79, 102, 127, 129, 162, 213, 236, 259, 261, 263]
  | 270 => [205]
  | 287 => [5, 85, 103, 126, 139, 151, 219, 237, 260, 273]
  | 503 => [231, 321, 499]
  | 799 => [79, 102, 129, 162, 213, 236, 259, 261, 263, 347, 370, 397, 430, 481, 504, 527, 531, 615, 617, 638, 663, 665, 698, 749, 772, 795, 797, 799]
  | 985 => [127, 447, 663, 803, 849, 981, 983]
  | _ => []

def plan (chosen : List Nat) : List Nat :=
  if chosen == [] then [83] else
  if chosen == [56] then [985] else
  if chosen == [127, 56] then [1, 6, 12, 16, 17, 23, 25, 39, 48, 52, 62, 63, 75, 86, 98, 100, 111, 113, 270, 24, 42, 119, 175, 235, 243, 91, 287, 799] else
  if chosen == [447, 56] then [1, 6, 12, 16, 17, 23, 25, 39, 48, 52, 62, 63, 75, 86, 98, 100, 111, 113, 270, 24, 42, 119, 175, 235, 243, 91, 263, 287] else
  if chosen == [663, 56] then [1, 6, 12, 16, 17, 23, 25, 39, 48, 52, 62, 63, 75, 86, 98, 100, 111, 113, 270, 24, 42, 119, 175, 235, 243, 91, 263, 287] else
  if chosen == [803, 56] then [1, 6, 12, 16, 17, 23, 25, 39, 48, 52, 62, 63, 75, 86, 98, 100, 111, 113, 270, 24, 42, 119, 175, 235, 243, 91, 263, 287] else
  if chosen == [849, 56] then [1, 6, 12, 16, 17, 23, 25, 39, 48, 52, 62, 63, 75, 86, 98, 100, 111, 113, 270, 24, 42, 119, 175, 235, 243, 91, 263, 287] else
  if chosen == [981, 56] then [1, 6, 12, 16, 17, 23, 25, 39, 48, 52, 62, 63, 75, 86, 98, 100, 111, 113, 270, 24, 42, 119, 175, 235, 243, 91, 263, 287] else
  if chosen == [983, 56] then [1, 6, 12, 16, 17, 23, 25, 39, 48, 52, 62, 63, 75, 86, 98, 100, 111, 113, 270, 24, 42, 119, 175, 235, 243, 91, 263, 287] else
  if chosen == [79] then [1, 6, 12, 16, 17, 23, 25, 39, 48, 52, 62, 63, 75, 86, 98, 100, 111, 113, 270, 24, 42, 119, 175, 235, 243, 91, 217, 985, 287] else
  []

set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

theorem bits_eq (i : Nat) (hi : i < 1140) : bitmap.testBit i = loss (Twin.moves 2) i := by
  have cert : ∀ j ∈ List.range 1140, bitmap.testBit j = Twin.pattern 2 j := by
    decide +kernel
  rw [Twin.actual (n:=2) (by decide)]
  exact cert i (List.mem_range.mpr hi)

theorem bits_ok (i : Nat) : bitmap.testBit i = true →
    i < 1140 ∧ loss (Twin.moves 2) i = true := by
  intro hi
  have lt : i < 1140 := by
    apply Nat.lt_of_not_ge
    intro he
    have e : bitmap >>> 1140 = 0 := by decide +kernel
    have h := Nat.testBit_shiftRight (i:=1140) (j:=i-1140) bitmap
    rw [e, Nat.add_sub_of_le he,hi] at h
    simp at h
  exact ⟨lt,(bits_eq i lt).symm.trans hi⟩

def diff : List Nat → Nat
  | [] => 0
  | i::is => (bitmap >>> i) ||| diff is

theorem diff_ok (is : List Nat) (s : Nat) :
    (diff is).testBit s = true ↔ ∃ i ∈ is, bitmap.testBit (i+s) = true := by
  induction is with
  | nil => simp [diff]
  | cons a as ih => simp [diff,Nat.testBit_or,Nat.testBit_shiftRight,ih]

def bad := diff ((List.range 1140).filter bitmap.testBit)

theorem demands : ∀ i ∈ rows, i < 1140 ∧ bitmap.testBit i = false ∧
    ∀ k ∈ List.range (i+1), bitmap.testBit k = true →
      bad.testBit (i-k) = true ∨ i-k ∈ options i := by
  decide +kernel

def Hits (S : List Nat) (i : Nat) := ∃ s ∈ S, s ∈ options i

theorem necessary {S : List Nat} {f : Nat → Bool}
    (rules : Rules S f)
    (eq : ∀ i, i < 1140 → f i = loss (Twin.moves 2) i) :
    ∀ i ∈ rows, Hits S i := by
  have same (j : Nat) (lt : j < 1140) : f j = bitmap.testBit j :=
    (eq j lt).trans (bits_eq _ lt).symm
  intro i hi
  obtain ⟨lt,win,cover⟩ := demands i hi
  have h : Hit S f i := by
    apply Classical.byContradiction
    intro h
    have e := (rules i).mpr h
    rw [same _ lt,win] at e
    contradiction
  obtain ⟨k,s,hs,e,hk⟩ := h
  rw [same _ (by omega)] at hk
  refine ⟨s,hs,?_⟩
  have c := cover k (List.mem_range.mpr (by omega)) hk
  rw [show i-k=s by omega] at c
  rcases c with hb|ok
  · obtain ⟨a,ha,hb⟩ := (diff_ok _ _).mp hb
    have ha' := (List.mem_filter.mp ha).2
    have fa := (same a (bits_ok a ha').1).trans ha'
    have fb := (same (a+s) (bits_ok _ hb).1).trans hb
    exact False.elim ((rules _).mp fb ⟨a,s,hs,rfl,fa⟩)
  · exact ok

theorem pack {S : List Nat} {xs : List Nat}
    (sep : xs.Pairwise (fun i j => ∀ s ∈ options i, s ∉ options j))
    (hits : ∀ i ∈ xs, Hits S i) : xs.length ≤ S.length := by
  induction xs generalizing S with
  | nil => simp
  | cons i xs ih =>
    obtain ⟨s,hs,h⟩ := hits i List.mem_cons_self
    obtain ⟨d,ds⟩ := List.pairwise_cons.mp sep
    have e : xs.length ≤ (S.erase s).length := by
      apply ih ds
      intro j hj
      obtain ⟨a,ha,h'⟩ := hits j (List.mem_cons_of_mem _ hj)
      have ne : a ≠ s := by rintro rfl; exact d j hj a h h'
      exact ⟨a,(List.mem_erase_of_ne ne).mpr ha,h'⟩
    rw [List.length_erase_of_mem hs] at e
    have := List.length_pos_of_mem hs
    rw [List.length_cons]
    omega

def freshRow (used : List Nat) (i : Nat) : Bool :=
  decide (i ∈ rows ∧ ∀ s ∈ used, s ∉ options i)

def check : Nat → List Nat → Bool
  | 0, _ => true
  | k+1, used =>
    let xs := plan used
    if xs.length = 1 then
      let i := xs.headD 0
      freshRow used i && (options i).all (fun s => check k (s::used))
    else
      decide (k+1 ≤ xs.length ∧
        xs.Pairwise (fun i j => ∀ s ∈ options i, s ∉ options j)) &&
        xs.all (freshRow used)

theorem sound (k : Nat) (used S : List Nat)
    (cert : check k used = true)
    (hits : ∀ i, freshRow used i = true → Hits S i) :
    k ≤ S.length := by
  induction k generalizing used S with
  | zero => omega
  | succ k ih =>
    rw [check] at cert
    dsimp only at cert
    split at cert
    · obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp cert
      obtain ⟨s,hs,ho⟩ := hits _ a
      have lb := ih (s::used) (S.erase s) (List.all_eq_true.mp b s ho) (by
        intro j hj
        simp only [freshRow,decide_eq_true_eq,List.forall_mem_cons] at hj
        obtain ⟨u,hu,h'⟩ := hits j (decide_eq_true (show j ∈ rows ∧ ∀ x ∈ used, x ∉ options j from ⟨hj.1,hj.2.2⟩))
        have ne : u ≠ s := by rintro rfl; exact hj.2.1 h'
        exact ⟨u,(List.mem_erase_of_ne ne).mpr hu,h'⟩)
      rw [List.length_erase_of_mem hs] at lb
      have := List.length_pos_of_mem hs
      omega
    · obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp cert
      obtain ⟨le,sep⟩ := of_decide_eq_true a
      exact Nat.le_trans le (pack sep fun i hi => hits i (List.all_eq_true.mp b i hi))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem verified : check 30 [] = true := by decide +kernel

theorem lower {S : List Nat} {f : Nat → Bool}
    (rules : Rules S f) (eq : ∀ i, i < 1140 → f i = loss (Twin.moves 2) i) :
    30 ≤ S.length := by
  apply sound 30 [] S verified
  intro i hi
  exact necessary rules eq i (of_decide_eq_true hi).1


theorem max_lower {S : List Nat} {f : Nat → Bool} {M : Nat}
    (rules : Rules S f) (eq : ∀ i, i < 1140 → f i = loss (Twin.moves 2) i)
    (bd : ∀ s ∈ S, s ≤ M) : 231 ≤ M := by
  obtain ⟨s,h,m⟩ := necessary rules eq 503 (by decide +kernel)
  have : ∀ x ∈ options 503, 231 ≤ x := by decide +kernel
  exact Nat.le_trans (this s m) (bd _ h)

end Twin.Inverse
