import Block
import Counter.Period

namespace PureExp
open R16
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

def mem (L : List Nat) (s : Nat) := s ∈ L
def source (n : Nat) := Counter.loss (Counter.moves n)
def values (n : Nat) := code (source n)
def common : List Nat := Counter.base.map move ++ fixed
def maxMove (n : Nat) := 22464*n-14064
def steps (n : Nat) := maxMove n :: common
def lengthG (n : Nat) := 22464*n*2^n

theorem base_ok :
    common.length=48 ∧ common.Nodup ∧ 22323 ∈ common ∧
    ∀ t ∈ common, 0<t ∧ t≤22323 := by decide +kernel

theorem move_ok {n : Nat} (hn : 2≤n) :
    (steps n).Nodup ∧ (steps n).length=49 ∧ maxMove n ∈ steps n ∧
    (∀ s ∈ steps n, 0<s ∧ s≤maxMove n) := by
  obtain ⟨l,nd,_,bd⟩ := base_ok
  have big : 22323 < maxMove n := by unfold maxMove;omega
  refine ⟨List.nodup_cons.mpr ⟨fun h => (Nat.not_le_of_gt big) (bd _ h).2,nd⟩,
    by unfold steps;rw [List.length_cons,l], List.mem_cons_self,?_⟩
  intro s h
  change s ∈ maxMove n :: common at h
  rcases List.mem_cons.mp h with e|m
  · omega
  · have := bd _ m
    omega

theorem rule_eq (n : Nat) : mem (steps n)=lift (mem (Counter.moves n)) := by
  have eq : steps n = (Counter.moves n).map move ++ fixed := by
    simp only [steps,common,Counter.moves,List.map_cons,List.cons_append]
    have v : move (Counter.extra n) = maxMove n := by
      unfold move Counter.extra Counter.q Counter.offset maxMove
      omega
    rw [v]
  funext s
  rw [eq]
  apply propext
  simp only [mem,lift,moves,List.mem_append,List.mem_map,move]
  rw [or_comm]
  simp only [eq_comm]

theorem source_out {n : Nat} (hn : 2≤n) : Out (mem (Counter.moves n)) (source n) := by
  have c := Counter.plays (Counter.positive hn)
  intro i
  unfold source
  rw [c]
  apply not_congr
  constructor
  · rintro ⟨j,t,m,e,v⟩
    exact ⟨t,j,m,by omega,v⟩
  · rintro ⟨t,j,m,e,v⟩
    exact ⟨j,t,m,by omega,v⟩

theorem source_period {n : Nat} (hn : 2≤n) :
    Counter.Exact (source n) (192*n*2^n) := Counter.outcome hn

theorem from_zero {n : Nat} (hn : 2≤n) :
    PureGame.Pure (values n) (lengthG n) ∧
    (∀ d, PureGame.Tail (values n) d → lengthG n ∣ d) := by
  obtain ⟨pos,pure,least⟩ := source_period hn
  have e : lengthG n=117*(192*n*2^n) := by
    unfold lengthG
    rw [← Nat.mul_assoc 117,← Nat.mul_assoc 117]
  constructor
  · have r : Rep (code (source n)) (lengthG n) 0 :=
      (period _ _ _).mpr ⟨192*n*2^n,e,pos,fun i _ => pure i⟩
    exact ⟨r.1,fun i => r.2 i (Nat.zero_le _)⟩
  · rintro d ⟨hd,N,h⟩
    obtain ⟨q,rfl,_,x⟩ := (period (source n) d N).mp ⟨hd,h⟩
    obtain ⟨a,w⟩ := least q ⟨N/117,x⟩
    exact ⟨a,by rw [e,w,Nat.mul_assoc 117]⟩

theorem spectrum {n : Nat} (hn : 2≤n) :
    Spec (values n) (22464*n*2^n) 0 := by
  obtain ⟨pure,least⟩ := from_zero hn
  intro d N
  constructor
  · rintro ⟨hd,h⟩
    exact ⟨hd,least d ⟨hd,N,h⟩,Nat.zero_le _⟩
  · rintro ⟨pos,⟨t,rfl⟩,_⟩
    refine ⟨pos,fun i _ => ?_⟩
    change values n (i+lengthG n*t) = values n i
    clear pos
    induction t with
    | zero => simp
    | succ t ih => rw [Nat.mul_succ,← Nat.add_assoc,pure.2,ih]

/-- The exponent is proportional to the actual maximum move, with no floors. -/
theorem rate {n : Nat} (hn : 2≤n) :
    2^(maxMove n) ≤ (lengthG n)^22464 := by
  have a : 2^n ≤ lengthG n := Nat.le_mul_of_pos_left _ (by omega : 0<22464*n)
  calc
    2^(maxMove n) ≤ 2^(n*22464) := Nat.pow_le_pow_right (by decide) (by unfold maxMove;omega)
    _ = (2^n)^22464 := Nat.pow_mul _ _ _
    _ ≤ (lengthG n)^22464 := Nat.pow_le_pow_left a 22464

theorem game {n : Nat} (hn : 2≤n) :
    PureGame.Positive (mem (steps n)) ∧ PureGame.IsSG (mem (steps n)) (values n) ∧
    (∀ g, PureGame.IsSG (mem (steps n)) g → g=values n) ∧
    (fun i => values n i=0) = profile ∧
    (∀ i, values n i≤10) ∧ values n 112=10 ∧
    (∀ i, values n (117*i+90)=7 ↔ source n i=true) := by
  have pos : Pos (mem (Counter.moves n)) := Counter.positive hn
  obtain ⟨a,b,c,d,e,f,g,_⟩ := general pos (source_out hn)
  rw [rule_eq]
  exact ⟨a,b,c,d,e,f,g⟩

end PureExp
