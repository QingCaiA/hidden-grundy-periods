import Columns
import Few
/-! A concrete obstruction for attempts to edit the Few table. -/
namespace Gate
open R16 Height13.Few

def drop48 (T : Rule) (s : Nat) := lift T s ∧ s≠48
def add43 (T : Rule) (s : Nat) := lift T s ∨ s=43

theorem obstruction {T S : Rule} {g : Nat → Nat} {M : Nat}
    (ht : Pos T) (bd : ∀ t, T t → t≤M)
    (edit : S=drop48 T ∨ S=add43 T) (sg : SG S g) :
    (∀ n, g n=0 ↔ PureExp.profile n) ∧ Tail g 91 := by
  have keep (s : Nat) (h : s ∈ fixed) (ne : s≠48) : S s := by
    rcases edit with rfl|rfl
    · exact ⟨.inl h,ne⟩
    exact .inl (.inl h)
  have stable (s : Nat) (h : S s) : s ∈ fixed ∨ s=43 ∨ (s%13=2 ∧ s≤91*M) := by
    have a : lift T s ∨ s=43 := by
      rcases edit with rfl|rfl
      · exact .inl h.1
      exact h
    rcases a with (f | ⟨t,x,d,y,rfl⟩)|k
    · exact .inl f
    · have : d=50 := by simpa [offsets] using y
      have := ht t x
      have := bd t x
      exact .inr (.inr (by omega))
    exact .inr (.inl k)
  have safe (s : Nat) (h : S s) : s%13 ∈ Rank.D7 := by
    rcases stable s h with x|rfl|⟨x,_⟩
    · exact (show ∀ i ∈ fixed, i%13 ∈ Rank.D7 by decide +kernel) s x
    · decide
    rw [x]
    decide
  have pos : Pos S := by
    intro s h
    have := safe s h
    apply Nat.pos_of_ne_zero
    intro z
    simp [Rank.D7, show s=0 by omega] at this
  apply Rank.seven (M:=91*M+80) pos sg _ (.inr (keep 11 (by decide) (by decide)))
    safe (by decide) (by decide)
  · left
    constructor
    · intro s h m
      have f := stable s h
      simp [fixed] at f
      simp at m
      have : s=11 ∨ s=48 ∨ s=74 := by omega
      rcases this with rfl|rfl|rfl
      · exact ⟨80,keep _ (by decide) (by decide),.inl rfl⟩
      · rcases edit with rfl|rfl
        · exact (h.2 rfl).elim
        · exact ⟨43,Or.inr rfl,.inl rfl⟩
      exact ⟨17,keep _ (by decide) (by decide),.inl rfl⟩
    · intro s h _
      have f := stable s h
      simp [fixed] at f
      left
      omega
  · intro s m
    apply keep
    · simp [fixed] at m ⊢
      omega
    · simp at m; omega

theorem separates {T S : Rule} {g : Nat → Nat} {M : Nat} {p : Bits}
    (ht : Pos T) (bd : ∀ t, T t → t≤M) (non : ¬ Tail p 1)
    (edit : S=drop48 T ∨ S=add43 T) (sg : SG S g) : g ≠ code p := by
  obtain ⟨N,h⟩ := (obstruction ht bd edit sg).2
  intro eq
  rw [eq,period] at h
  obtain ⟨q,e,f⟩ := h
  exact non ⟨_,by rwa [show q=1 by omega] at f⟩

end Gate

namespace Gate
open R16 Height13.Few
set_option maxRecDepth 100000
set_option maxHeartbeats 48000000

theorem times {g : Nat → Nat} {q a} (h : Rep g q a) {i : Nat}
    (lo : a≤i) (k : Nat) : g (i+q*k)=g i := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ,←Nat.add_assoc,h.2 _ (by omega),ih]

/-- One tested displacement controls an entire arithmetic progression,
    starting when its upper endpoint is guaranteed to be on the tail. -/
theorem progression {g : Nat → Nat} {q a s} (h : Rep g q a) (big : a≤s)
    (test : ∀ i : Fin (a+q), g i.val ≠ g (i.val+s)) (j k : Nat) :
    g j ≠ g (j+(s+q*k)) := by
  rw [←Nat.add_assoc,times h (show a≤j+s by omega)]
  induction j using Nat.strongRecOn with
  | ind j ih =>
    by_cases sm : j<a+q
    · exact test ⟨_,sm⟩
    have e := h.1
    have f := ih (j-q) (by omega)
    rw [← h.2 (j-q) (by omega),← h.2 (j-q+s) (by omega),
      Nat.add_right_comm (j-q) s,Nat.sub_add_cancel (by omega)] at f
    exact f

/-- The finite table is packed in base 16, least significant nibble first. -/
def digits (b : Bool) : Nat := if b then
   0x614032211003251403221100423140322110062517052211003261403221100325160522110062514032211003271403221100325140322110042314032211007261506221100326140322110032516052211006251403221100325140322110032514032211004231403221100
  else
   0x6251605221100325140322110032514032211006251403221100325140322110032514032211004231403221100
def cutAt (b : Bool) := if b then 128 else 0
def read (b : Bool) (n : Nat) :=
  let a := cutAt b
  let k := if n<a then n else a+(n-a)%91
  ((digits b) >>> (4*k))%16
def small (b : Bool) : List Nat :=
  if b then [2,3,5,8,11,17,41,43,48,74,80] else [2,3,5,8,11,17,41,74,80]
def edited (b : Bool) (T : Rule) := if b then add43 T else drop48 T

theorem shift (b : Bool) : Rep (read b) 91 (cutAt b) := by
  refine ⟨by decide,?_⟩
  intro n hn
  unfold read
  dsimp only
  rw [ite_eq_right (by omega),ite_eq_right (by omega),show (n+91-cutAt b)%91=(n-cutAt b)%91 by omega]

theorem members (b : Bool) {T : Rule} (ht : Pos T) (one : T 1) (s : Nat) :
    edited b T s ↔ s ∈ small b ∨ ∃ t, T t ∧ 2≤t ∧ s=91*t-50 := by
  have f : lift T s ↔ s ∈ fixed ∨ ∃ t, T t ∧ s=91*t-50 := by
    simp [lift,Ports.moves,offsets]
  have short : (s ∈ fixed ∨ s=41) ↔ s ∈ fixed ∨ ∃ t, T t ∧ t=1 ∧ s=91*t-50 := by
    constructor
    · rintro (h|h)
      · exact .inl h
      · exact .inr ⟨1,one,rfl,h⟩
    · rintro (h|⟨t,_,rfl,w⟩)
      · exact .inl h
      · exact .inr w
  have e : lift T s ↔ (s ∈ fixed ∨ s=41) ∨ ∃ t, T t ∧ 2≤t ∧ s=91*t-50 := by
    rw [f,short]
    constructor
    · rintro (h|⟨t,h,rfl⟩)
      · exact .inl (.inl h)
      have := ht t h
      by_cases u : t=1
      · exact .inl (.inr ⟨t,h,u,rfl⟩)
      exact .inr ⟨t,h,by omega,rfl⟩
    · rintro ((h|⟨t,h,_,rfl⟩)|⟨t,h,_,rfl⟩)
      · exact .inl h
      · exact .inr ⟨t,h,rfl⟩
      · exact .inr ⟨t,h,rfl⟩
  have big : (∃ t, T t ∧ 2≤t ∧ s=91*t-50) → 132≤s := by
    rintro ⟨t,_,_,rfl⟩;omega
  by_cases more : ∃ t, T t ∧ 2≤t ∧ s=91*t-50
  · have := big more
    cases b <;> simp [edited,drop48,add43,e,more] <;> omega
  · cases b <;> simp [edited,drop48,add43,e,more,small,fixed] <;> omega

theorem table (b : Bool) : SG (fun s => s ∈ small b) (read b) := by
  have test : ∀ z : Bool, ∀ i : Fin 299,
      (∀ s ∈ small z, s≤i.val → read z (i.val-s)≠read z i.val) ∧
      read z i.val≤7 ∧
      ∀ v : Fin 7, v.val<read z i.val →
        ∃ s ∈ small z, s≤i.val ∧ read z (i.val-s)=v.val := by decide +kernel
  have ub : ∀ z : Bool, ∀ s ∈ small z, s≤80 := by decide +kernel
  have a : cutAt b≤128 := by cases b <;> decide
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases y : i<299
    · obtain ⟨sep,cap,low⟩ := test b ⟨i,y⟩
      constructor
      · rintro ⟨s,j,sm,e,v⟩
        exact sep s sm (by change s≤i;omega) (by change read b (i-s)=_; rwa [show i-s=j by omega])
      · intro v hv
        change read b i≤7 at cap
        obtain ⟨s,sm,le,h⟩ := low ⟨v,by omega⟩ hv
        change s≤i at le
        exact ⟨s,i-s,sm,by omega,h⟩
    have z := ih (i-91) (by omega)
    have e : read b i=read b (i-91) := by
      have h := (shift b).2 (i-91) (by omega)
      rwa [Nat.sub_add_cancel (by omega)] at h
    constructor
    · rintro ⟨s,j,sm,k,v⟩
      have := ub b s sm
      apply z.1
      refine ⟨s,j-91,sm,by omega,?_⟩
      rw [←(shift b).2 (j-91) (by omega),Nat.sub_add_cancel (by omega),v,e]
    intro v hv
    obtain ⟨s,j,sm,k,h⟩ := z.2 v (by omega)
    have := ub b s sm
    exact ⟨s,j+91,sm,by omega,((shift b).2 j (by omega)).trans h⟩

theorem realized (b : Bool) {T : Rule} (ht : Pos T) (one : T 1) :
    Pos (edited b T) ∧ SG (edited b T) (read b) := by
  have sep : ∀ z : Bool, ∀ i : Fin (cutAt z+91), read z i.val ≠ read z (i.val+132) := by
    decide +kernel
  have lo : cutAt b≤132 := by cases b <;> decide
  constructor
  · intro s hs
    rcases (members b ht one s).mp hs with m|⟨t,_,_,rfl⟩
    · exact (show ∀ z : Bool, ∀ t ∈ small z, 0<t by decide +kernel) b s m
    omega
  intro i
  constructor
  · rintro ⟨s,j,hs,h,v⟩
    rcases (members b ht one s).mp hs with m|⟨t,_,_,rfl⟩
    · exact (table b i).1 ⟨s,j,m,h,v⟩
    exact progression (shift b) lo (sep b) j (t-2) (by
      rwa [show j+(132+91*(t-2))=i by omega])
  intro v hv
  obtain ⟨s,j,m,h,e⟩ := (table b i).2 v hv
  exact ⟨s,j,(members b ht one s).mpr (.inl m),h,e⟩

theorem exact (b : Bool) : Spec (read b) 91 (cutAt b) := by
  have rotate : ∀ z : Bool, ∀ r : Fin 91, r.val≠0 →
      ∃ j : Fin 91, read z (cutAt z+j.val+r.val) ≠ read z (cutAt z+j.val) := by decide +kernel
  have sh := shift b
  intro d N
  constructor
  · intro h
    have late := BinaryCut.earlier sh h
    have dv : 91 ∣ d := by
      apply Nat.dvd_of_mod_eq_zero
      apply Classical.byContradiction
      intro nz
      obtain ⟨j,bad⟩ := rotate b ⟨d%91,by omega⟩ nz
      apply bad
      change read b (cutAt b+j.val+d%91)=_
      rw [←times sh (show cutAt b≤cutAt b+j.val+d%91 by omega) (d/91),
        Nat.add_assoc,Nat.mod_add_div,late.2 _ (by omega)]
    refine ⟨h.1,dv,?_⟩
    cases b with
    | false => exact Nat.zero_le _
    | true =>
      change 128≤N
      apply Nat.le_of_not_gt
      intro hN
      obtain ⟨k,rfl⟩ := dv
      have pos := h.1
      have x := h.2 127 (by omega)
      rw [show 127+91*k=218+91*(k-1) by omega,times sh (by decide)] at x
      exact (show read true 218≠read true 127 by decide +kernel) x
  · rintro ⟨hd,⟨k,rfl⟩,hN⟩
    exact ⟨hd,fun i hi => times sh (by omega) k⟩

theorem main {T : Rule} (ht : Pos T) (one : T 1) (b : Bool) :
    Pos (edited b T) ∧ SG (edited b T) (read b) ∧
    (∀ g, SG (edited b T) g → g=read b) ∧ Spec (read b) 91 (cutAt b) := by
  obtain ⟨pos,sg⟩ := realized b ht one
  exact ⟨pos,sg,fun _ h => sg_unique pos h sg,exact b⟩
end Gate
