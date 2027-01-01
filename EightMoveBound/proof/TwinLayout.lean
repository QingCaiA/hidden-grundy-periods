import Counter.Game
noncomputable section

/-! Two delays and seven signal columns. Adapted from Counter.Layout. -/
namespace Twin
open Counter

set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

def q : Nat := 134
def base : List Nat := [1, 6, 7, 8, 9, 11, 16, 17, 22, 26, 30, 31, 32, 37, 42, 43, 44, 45, 49, 52, 56, 57, 58, 103, 125, 127, 128, 129]
def anchors : List Nat := [0, 14, 27, 29, 50, 68, 88, 115]
def startCol : Nat := 4
def restCol : Nat := 101
def negCol : Nat := 2
def passCol : Nat := 47
def zeroCol : Nat := 48
def carryCol : Nat := 54
def bitCol : Nat := 65
def extra (o n : Nat) := q*n-o
def moves (n : Nat) := extra 63 n :: extra 37 n :: base
def period (n : Nat) := q*n*2^n

theorem base_spec : base.Nodup ∧ base.length = 28 ∧ 129 ∈ base ∧
    ∀ s ∈ base, 0 < s ∧ s ≤ 129 := by decide +kernel

theorem move_spec {n : Nat} (hn : 2 ≤ n) :
    (moves n).Nodup ∧ (moves n).length = 30 ∧ extra 37 n ∈ moves n ∧
      ∀ s ∈ moves n, 0 < s ∧ s ≤ extra 37 n := by
  obtain ⟨nd,len,_,bd⟩ := base_spec
  have big : 129 < extra 63 n ∧ extra 63 n < extra 37 n := by unfold extra q; omega
  refine ⟨?_,by rw [moves,List.length_cons,List.length_cons,len],
      List.mem_cons_of_mem _ List.mem_cons_self,?_⟩
  · rw [moves,List.nodup_cons,List.nodup_cons,List.mem_cons]
    refine ⟨?_,?_,nd⟩
    · rintro (e|e)
      · omega
      have := bd _ e
      omega
    intro e
    have := bd _ e
    omega
  intro s hs
  rw [moves,List.mem_cons,List.mem_cons] at hs
  rcases hs with e|e|e
  · omega
  · omega
  have := bd _ e
  omega

theorem positive {n : Nat} (hn : 2 ≤ n) : ∀ s ∈ moves n, 0 < s :=
  fun s hs => ((move_spec hn).2.2.2 s hs).1

/-- p is the pulse, r the complement of the next pulse, x the old bit,
    c the effective carry input. All remaining columns outside the anchors win. -/
def showRow (p r x c : Bool) (i : Nat) : Bool :=
  if i == startCol then p
  else if i == restCol then r
  else if i == negCol then !x
  else if i == passCol then x && !c
  else if i == zeroCol then !x && !c
  else if i == carryCol then x && c
  else if i == bitCol then xor x c
  else anchors.contains i

def live (i : Nat) : Bool :=
  ([startCol,restCol,negCol,passCol,zeroCol,carryCol,bitCol] ++
    anchors).contains i

theorem row_spec (p r x c : Bool) :
    showRow p r x c startCol = p ∧ 
    showRow p r x c restCol = r ∧ showRow p r x c bitCol = xor x c ∧
    showRow p r x c carryCol = (x && c) ∧
    (∀ i ∈ anchors, showRow p r x c i = true) ∧
    (∀ i ∈ List.range q, showRow p r x c i = true → live i = true) := by
  have cert : ∀ a b d e : Bool, ∀ i ∈ List.range q,
      showRow a b d e i = true → live i = true := by decide +kernel
  exact ⟨rfl,rfl,rfl,rfl,by revert p r x c; decide +kernel,cert p r x c⟩

/-- Bounds on a delayed row. In the previous row only the look-ahead signal
    and carry need to be known. In each long-delay row only one bit is needed. -/
def prev (upper active p y : Bool) (j : Nat) : Bool :=
  active && (if j == restCol then !p else if j == carryCol then y
    else if upper then live j else anchors.contains j)

def distant (upper : Bool) (port : Nat) (value : Bool) (j : Nat) : Bool :=
  if j == port then value else upper && live j

def shortInput (p r x y active upper : Bool) (i s : Nat) : Bool :=
  if s ≤ i then showRow p r x (p || y) (i-s)
  else prev upper active p y (q+i-s)

def longInput (offset : Nat) (r x upper : Bool) (i : Nat) : Bool :=
  if i+offset < q then distant upper bitCol x (i+offset)
  else distant upper startCol (!r) (i+offset-q)

def blocked (p r x y active upper : Bool) (i : Nat) : Bool :=
  longInput 63 r x upper i || longInput 37 r x upper i || base.any (shortInput p r x y active upper i)

/-- The lower and upper tests agree. Inactive means the very first row. -/
theorem table (p r x y active upper : Bool)
    (sp : p = true → r = true)
    (init : active = false → p = true ∧ r = true ∧ x = false ∧ y = false)
    (i : Nat) (hi : i < q) :
    blocked p r x y active upper i = !showRow p r x (p || y) i := by
  have cert : ∀ p r x y active upper : Bool,
      (p = true → r = true) →
      (active = false → p = true ∧ r = true ∧ x = false ∧ y = false) →
      ∀ i ∈ List.range q,
        blocked p r x y active upper i = !showRow p r x (p || y) i := by
    decide +kernel
  exact cert p r x y active upper sp init i (List.mem_range.mpr hi)

theorem rigid (i : Nat) (hi : i < q)
    (h : ∀ a ∈ anchors, live ((i+a)%q) = true) : i = 0 := by
  have cert : ∀ i ∈ List.range q, (∀ a ∈ anchors, live ((i+a)%q) = true) → i = 0 :=
    by decide +kernel
  exact cert i (List.mem_range.mpr hi) h

end Twin
