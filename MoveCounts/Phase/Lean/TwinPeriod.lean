import TwinRules
import Counter.Period

/-! Adapted from Counter.Period. Use the new table to force row alignment. -/
namespace Twin
open Counter

theorem pure_period {n : Nat} (hn : 2 ≤ n) (i : Nat) :
    pattern n (i+period n) = pattern n i := by
  have he : q*(i/q+n*2^n)+i%q = i+period n := by
    rw [Nat.mul_add,Nat.add_right_comm,Nat.div_add_mod,period,Nat.mul_assoc]
  obtain ⟨p,r,x,c⟩ := signals_repeat hn (i/q)
  rw [← he, at_col n _ _ (Nat.mod_lt _ (by decide))]
  change row _ _ _ = row n (i/q) (i%q)
  unfold row
  rw [p,r,x,c]

/-- A whole set of anchor columns distinguishes a row boundary. -/
theorem alignment {n d : Nat} (hn : 2 ≤ n) (h : Tail (pattern n) d) : q ∣ d := by
  obtain ⟨N,H⟩ := h
  apply Nat.dvd_of_mod_eq_zero
  apply rigid _ (Nat.mod_lt _ (by decide))
  intro a ha
  have ha' : ∀ i ∈ anchors, i < q := by decide
  have eq := H (q*N+a) (by unfold q; omega)
  rw [at_col _ _ _ (ha' a ha), (fields hn N).2.2.2.2.1 a ha] at eq
  have e := (fields hn ((q*N+a+d)/q)).2.2.2.2.2 _ (Nat.mod_lt _ (by decide)) eq
  rwa [show (q*N+a+d)%q = (d%q+a)%q by unfold q; omega] at e

theorem forced {n d f} (hn : 2 ≤ n) (hf : Rules (moves n) f) (h : Tail f d) :
    period n ∣ d := by
  have he := unique (positive hn) hf (pattern_rules hn)
  subst f
  have hq : 0 < q := by decide
  have hn' : 0 < n := by omega
  obtain ⟨s,rfl⟩ := alignment hn h
  have hs := restrictTail hq h (fun g => g startCol)
  have sync (t : Nat) : pattern n (q*t+startCol) = true ↔ n ∣ t := by
    rw [at_col _ _ _ (by decide), (fields hn t).1, pulse_spec]
  obtain ⟨r,rfl⟩ := marker hn' sync hs
  have hb := restrictTail hq h (fun g => g bitCol)
  have hw := restrictTail hn' hb (fun g => val (bits n g))
  have word (k : Nat) :
      val (bits n fun j => pattern n (q*(n*k+j)+bitCol)) = (k+1)%2^n := by
    have e (t : Nat) : pattern n (q*t+bitCol) = bit n t :=
      (at_col _ _ _ (by decide)).trans (fields hn t).2.2.1
    simp only [e]
    exact words hn _
  obtain ⟨k,hk⟩ := wrap (by exact Nat.pow_pos (by decide)) word hw
  exact ⟨k,by rw [hk]; simp only [period,Nat.mul_assoc]⟩

theorem exact_of_rules {n f} (hn : 2 ≤ n) (hf : Rules (moves n) f) :
    Exact f (period n) := by
  refine ⟨Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (Nat.pow_pos (by decide)),
    ?_,fun _ => forced hn hf⟩
  rw [unique (positive hn) hf (pattern_rules hn)]
  exact pure_period hn

theorem outcome {n : Nat} (hn : 2 ≤ n) :
    Exact (loss (moves n)) (period n) :=
  exact_of_rules hn (plays (positive hn))


theorem explicit (n : Nat) (hn : 2 ≤ n) :
    (moves n).Nodup ∧ (moves n).length = 30 ∧ 134*n-37 ∈ moves n ∧
    (∀ s ∈ moves n, 0 < s ∧ s ≤ 134*n-37) ∧
    Rules (moves n) (loss (moves n)) ∧ Exact (loss (moves n)) (134*n*2^n) ∧
    2^(134*n-37) ≤ (134*n*2^n)^134 := by
  obtain ⟨nd,len,mem,bnd⟩ := move_spec hn
  refine ⟨nd,len,mem,bnd,plays (positive hn),outcome hn,?_⟩
  have a : 2^n ≤ 134*n*2^n := Nat.le_mul_of_pos_left _ (by omega : 0<134*n)
  calc
    2^(134*n-37) ≤ 2^(n*134) := Nat.pow_le_pow_right (by decide) (by omega)
    _ = (2^n)^134 := Nat.pow_mul _ _ _
    _ ≤ (134*n*2^n)^134 := Nat.pow_le_pow_left a 134

end Twin
