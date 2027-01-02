import FourWindow

namespace PhaseCount
open PureGame PureGame.Rigidity Delay
set_option maxHeartbeats 2600000
variable {S : Nat → Prop} {g : Nat → Nat} {M p c : Nat} {front : Bool}

/-- Native forward delays 13d+6 and backward delays 13a−6, a positive.
    The witness pair may have repetitions. This also covers zero or one lag. -/
def fewLags (S : Nat → Prop) (front : Bool) :=
  ∃ a b : Nat, ∀ i : Nat, (if front then S (13*i+6) else 0<i ∧ S (13*i-6)) → i=a ∨ i=b

theorem twoOfLags (h : fewLags S front) : two S (dir front) := by
  obtain ⟨a,b,f⟩ := h
  cases front
  · refine ⟨13*a-6,13*b-6,?_⟩
    intro s t r
    simp [dir] at r
    have e : 13*(s/13+1)-6=s := by omega
    have := f (s/13+1) (by simp [e,t])
    omega
  refine ⟨13*a+6,13*b+6,?_⟩
  intro s t r
  simp [dir] at r
  have e : 13*(s/13)+6=s := by omega
  have := f (s/13) (by simp [e,t])
  omega

theorem profile (sg : IsSG S g) (pos : ∀ s, S s → 0<s ∧ s≤M)
    (loss : Losses g 4) (few : fewLags S front) (no : ¬ Pure g 13) :
    PairGame S g M front := by
  have hs : Positive S := fun _ m => (pos _ m).1
  have hp : Pure (fun n => g n=0) 13 := by
    refine ⟨by decide,fun n => propext ?_⟩
    change g (n+13)=0 ↔ g n=0
    rw [loss,loss,Nat.add_mod_right]
  rcases (boundary13_iff hs sg hp).mp no with ⟨seven,_⟩|⟨_,word,pr⟩
  · have u := (loss 4).mpr (by decide)
    have v := (seven 4).mp u
    exact False.elim ((by decide : ¬(4%13=0 ∨ 4%13=1 ∨ 4%13=7)) v)
  have avoid : Avoids S [0,1,3,4,9,10,12] :=
    (avoids_iff hs sg word (by decide +kernel)).mp hp
  have b := base4 pr avoid
  exact ⟨sg,pos,(pr 6 (by decide)).mpr (by decide),avoid,
    palette (by decide) hs sg word b.1 b.2 test4,twoOfLags few⟩

theorem fourBound (sg : IsSG S g) (pos : ∀ s, S s → 0<s ∧ s≤M)
    (loss : Losses g 4) (few : fewLags S front) (l : Least g p) :
    p ≤ 13 * (base front)^((M+12)/13) := by
  by_cases pure : Pure g 13
  · have t := l.2 13 ⟨pure.1,0,fun n _ => pure.2 n⟩
    have h : 0 < (base front)^((M+12)/13) := Nat.pow_pos (by cases front <;> decide)
    omega
  exact stateBound (profile sg pos loss few pure) l

theorem savings (L : Nat) : 7776^L ≤ 2^(207*(L/16)+13*(L%16)) := by
  have e : 7776^16 ≤ 2^207 := by decide +kernel
  have small : 7776 ≤ 2^13 := by decide
  calc
    _ = 7776^(16*(L/16)+L%16) := by rw [Nat.add_comm,Nat.mod_add_div]
    _ = (7776^16)^(L/16)*7776^(L%16) := by rw [Nat.pow_add,Nat.pow_mul]
    _ ≤ (2^207)^(L/16)*(2^13)^(L%16) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left e _) (Nat.pow_le_pow_left small _)
    _ = _ := by rw [Nat.pow_add,Nat.pow_mul,Nat.pow_mul]

def lowerC (front : Bool) := if front then 6 else 5

theorem fourExponent (sg : IsSG S g) (pos : ∀ s, S s → 0<s ∧ s≤M)
    (loss : Losses g 4) (few : fewLags S front) (l : Least g p)
    (large : 6852≤M) (exp : 2^M ≤ p^c) : lowerC front ≤ c := by
  apply Classical.byContradiction
  intro bad
  let L := (M+12)/13
  have cap : (base front)^c ≤ 7776 := by
    cases front
    · have cc : c≤4 := by simp [lowerC] at bad;omega
      exact Nat.le_trans (Nat.pow_le_pow_right (by decide) cc) (by decide)
    have cc : c≤5 := by simp [lowerC] at bad;omega
    exact Nat.le_trans (Nat.pow_le_pow_right (by decide) cc) (by decide)
  have price : 13^c ≤ 2^20 := by
    have cc : c≤5 := by unfold lowerC at bad;split at bad <;> omega
    exact Nat.le_trans (Nat.pow_le_pow_right (by decide) cc) (by decide)
  have lt : 20 + (207*(L/16)+13*(L%16)) < M := by
    have r := Nat.mod_add_div L 16
    have o : L ≥ 528 := by unfold L;omega
    have u : 13*L ≤ M+12 := by unfold L;omega
    omega
  have final : p^c < 2^M := by
    calc
      _ ≤ (13*(base front)^L)^c := Nat.pow_le_pow_left (fourBound sg pos loss few l) _
      _ = 13^c*((base front)^c)^L := by
        rw [Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul,Nat.mul_comm L c]
      _ ≤ 2^20*7776^L := Nat.mul_le_mul price (Nat.pow_le_pow_left cap L)
      _ ≤ 2^20*2^(207*(L/16)+13*(L%16)) := Nat.mul_le_mul_left _ (savings L)
      _ = 2^(20+(207*(L/16)+13*(L%16))) := (Nat.pow_add _ _ _).symm
      _ < _ := Nat.pow_lt_pow_right (by decide) lt
  exact Nat.not_lt_of_ge exp final

theorem frontTwo (sg : IsSG S g) (pos : ∀ s, S s → 0<s ∧ s≤M)
    (loss : Losses g 4) (few : ∃ a b : Nat, ∀ i, S (13*i+6) → i=a ∨ i=b)
    (l : Least g p) :
    p ≤ 13*6^((M+12)/13) ∧ ∀ c : Nat, 6852≤M → 2^M≤p^c → 6≤c := by
  have h : fewLags S true := by simpa [fewLags] using few
  exact ⟨fourBound sg pos loss h l,fun _ => fourExponent sg pos loss h l⟩

theorem backTwo (sg : IsSG S g) (pos : ∀ s, S s → 0<s ∧ s≤M)
    (loss : Losses g 4) (few : ∃ a b : Nat, ∀ i, 0<i ∧ S (13*i-6) → i=a ∨ i=b)
    (l : Least g p) :
    p ≤ 13*7^((M+12)/13) ∧ ∀ c : Nat, 6852≤M → 2^M≤p^c → 5≤c := by
  have h : fewLags S false := by simpa [fewLags] using few
  exact ⟨fourBound sg pos loss h l,fun _ => fourExponent sg pos loss h l⟩

end PhaseCount
