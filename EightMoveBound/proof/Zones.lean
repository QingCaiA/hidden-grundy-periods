import Std
/-! Affine interval certificates. All comparisons hold on the entire nonnegative quadrant. -/
namespace Zones
set_option maxHeartbeats 1400000
noncomputable section
structure Cut where
  c : Nat
  x : Nat
  y : Nat

def zero : Cut := ⟨0,0,0⟩
def one : Cut := ⟨1,0,0⟩
def plus (a b : Cut) : Cut := ⟨a.c+b.c,a.x+b.x,a.y+b.y⟩
def below (a b : Cut) : Bool := decide (a.c≤b.c) && decide (a.x≤b.x) && decide (a.y≤b.y)
def ev (u v : Nat) (a : Cut) := a.c + a.x*u + a.y*v
variable {u v i k : Nat} {a b q : Cut}

theorem le (h : below a b = true) : ev u v a ≤ ev u v b := by
  simp [below] at h
  exact Nat.add_le_add (Nat.add_le_add h.1.1 (Nat.mul_le_mul_right u h.1.2))
    (Nat.mul_le_mul_right v h.2)

theorem add (u v : Nat) (a b : Cut) : ev u v (plus a b)=ev u v a + ev u v b := by
  simp only [ev,plus,Nat.add_mul]
  omega

structure Cell where
  lo : Cut
  hi : Cut
  digit : Nat
  paths : List (List Nat)

abbrev Tape := List Cell
def shift (d : Cut) (s : Tape) : Tape :=
  s.map fun t => ⟨plus t.lo d,plus t.hi d,t.digit,[]⟩

def Has (u v : Nat) (s : Tape) (i k : Nat) :=
  ∃ t ∈ s, ev u v t.lo ≤ i ∧ i < ev u v t.hi ∧ t.digit=k
variable {s t : Tape}
theorem cat : Has u v (s++t) i k ↔ Has u v s i k ∨ Has u v t i k := by
  simp only [Has,List.mem_append,or_and_right,exists_or]
theorem slide :
    Has u v (shift a s) i k ↔ ev u v a ≤ i ∧ Has u v s (i-ev u v a) k := by
  simp only [Has,shift,List.mem_map]
  constructor
  · rintro ⟨_,⟨c,m,rfl⟩,l,h,e⟩
    rw [add] at l h
    exact ⟨by omega,c,m,by omega,by omega,e⟩
  rintro ⟨d,c,m,l,h,e⟩
  exact ⟨_,⟨c,m,rfl⟩,by rw [add];omega,by rw [add];omega,e⟩

/-- The verifier reads indices only. A nonextending or invalid index cannot prove coverage. -/
def advance (s : Tape) (k : Nat) (p : Cut) (j : Nat) :=
  match s[j]? with
  | some t => if below t.lo p && (k==0 || k==t.digit) then t.hi else p
  | none => p
def cover (s : Tape) (k : Nat) (a b : Cut) (js : List Nat) :=
  below b (js.foldl (advance s k) a)
theorem chain {js : List Nat} (ok : cover s k a b js = true)
    (l : ev u v a ≤ i) (h : i < ev u v b) :
    ∃ d, Has u v s i d ∧ (k=0 ∨ k=d) := by
  have up := Nat.lt_of_lt_of_le h (le ok)
  clear ok h
  induction js generalizing a with
  | nil => exact False.elim (Nat.not_lt_of_ge l up)
  | cons j js ih =>
    simp only [List.foldl_cons] at up
    have f : ev u v (advance s k a j) ≤ i ∨ (∃ d, Has u v s i d ∧ (k=0 ∨ k=d)) := by
      unfold advance
      split
      next t eq =>
        split
        next e =>
          simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at e
          rcases Nat.lt_or_ge i (ev u v t.hi) with lt|ge
          · exact .inr ⟨t.digit,⟨t,List.mem_of_getElem? eq,Nat.le_trans (le e.1) l,lt,rfl⟩,e.2⟩
          exact .inl ge
        exact .inl l
      exact .inl l
    exact f.elim (fun hp => ih hp up) id

def separate (c d : Cell) (a : Cut) :=
  below (plus c.hi a) d.lo || below d.hi (plus c.lo a)

def passes (q : Cut) (pool : Tape) (c : Cell) :=
  decide (3≤c.digit) && below c.hi q &&
  (pool.all fun d => c.digit != d.digit || (separate c d zero && separate c d q)) &&
  ((List.range c.digit).all fun k =>
    decide (k<3) || cover pool k c.lo c.hi (c.paths[k-3]?.getD []))

def valid (q : Cut) (s pool : Tape) :=
  cover s 0 zero q (List.range s.length) && s.all (passes q pool)

theorem exclude {c : Cell} (l : ev u v c.lo ≤ i) (h : i < ev u v c.hi)
    (no : ∀ d ∈ t, c.digit=d.digit → separate c d a = true) :
    ¬Has u v t (i+ev u v a) c.digit := by
  rintro ⟨d,m,g,j,e⟩
  rcases Bool.or_eq_true_iff.mp (no d m e.symm) with z|z
  · have w := le (u:=u) (v:=v) z;rw [add] at w;omega
  have w := le (u:=u) (v:=v) z;rw [add] at w;omega

def twice (n : Nat) (p : Nat → Nat → Prop) (i k : Nat) :=
  p i k ∨ (n≤i ∧ p (i-n) k)

def Law (n : Nat) (p pred : Nat → Nat → Prop) :=
  (∀ i, i<n → ∃ k, p i k) ∧
  ∀ i k, twice n p i k →
    3≤k ∧ ¬twice n pred i k ∧ ∀ j, 3≤j → j<k → twice n pred i j

theorem verified (u v : Nat) (ok : valid q s t = true) :
    Law (ev u v q) (Has u v s) (Has u v t) := by
  obtain ⟨full,safe⟩ := Bool.and_eq_true_iff.mp ok
  constructor
  · intro i hi
    obtain ⟨d,m,_⟩ := chain full (u:=u) (v:=v) (i:=i) (by simp [ev,zero]) hi
    exact ⟨d,m⟩
  have localRule (i k : Nat) (f : Has u v s i k) :
      i<ev u v q ∧ 3≤k ∧ ¬Has u v t i k ∧ ¬Has u v t (i+ev u v q) k ∧
      ∀ j, 3≤j → j<k → Has u v t i j := by
    obtain ⟨c,m,l,h,rfl⟩ := f
    have test := List.all_eq_true.mp safe c m
    simp only [passes,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true,
      bne_iff_ne] at test
    obtain ⟨⟨⟨lo,ub⟩,sep⟩,hit⟩ := test
    refine ⟨Nat.lt_of_lt_of_le h (le ub),lo,?_,?_,?_⟩
    · have e := exclude (a:=zero) (t:=t) l h (fun d md f => ((sep d md).resolve_left (fun h => h f)).1)
      simpa [ev,zero] using e
    · exact exclude l h (fun d md f => ((sep d md).resolve_left (fun h => h f)).2)
    intro j lj hj
    obtain ⟨d,p,w⟩ := chain ((hit j (List.mem_range.mpr hj)).resolve_left (by omega)) l h
    rwa [show j=d by omega]
  intro i k e
  rcases e with f|⟨g,f⟩
  · obtain ⟨lt,d,n,_,w⟩ := localRule _ _ f
    exact ⟨d,fun x => x.elim n (fun y => Nat.not_le_of_gt lt y.1),fun j a b => .inl (w j a b)⟩
  obtain ⟨_,d,n,h,w⟩ := localRule _ _ f
  rw [Nat.sub_add_cancel g] at h
  exact ⟨d,fun x => x.elim h (fun y => n y.2),fun j a b => .inr ⟨g,w j a b⟩⟩
end
end Zones
