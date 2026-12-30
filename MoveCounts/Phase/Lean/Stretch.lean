import PureGame.Basic
namespace Delay

/-- The first row of a group may differ from all other rows in it. -/
abbrev Schedule := Nat → Bool → Nat
def label (w : Schedule) (k i : Nat) := w (i/k) (decide (i%k=0))
def back (L : Nat → Nat) (i h : Nat) := if h≤i then L (i-h) else 0

abbrev Frame := Nat × Nat × Nat × Nat
def frame (L : Nat → Nat) (i q : Nat) : Frame :=
  (L i, back L i 1, back L i q, back L (i+1) q)

theorem on_row (w : Schedule) {k j t : Nat} (h : t<k) :
    label w k (k*j+t)=w j (decide (t=0)) := by
  unfold label
  rw [Nat.mul_add_mod,Nat.mod_eq_of_lt h, Nat.add_comm (k*j), Nat.add_mul_div_left _ _ (by omega),
      Nat.div_eq_of_lt h,Nat.zero_add]

def Close (k t u v : Nat) : Prop :=
  t<k ∧ v<u ∧ (t=0 ↔ v=0) ∧ (t=1 ↔ v=1) ∧ (t+1=k ↔ v+1=u)

theorem reduce_width {k t} (h : t<k) : ∃ u v, 0<u ∧ u≤4 ∧ Close k t u v := by
  refine ⟨min t 2+1+min (k-1-t) 1,min t 2,?_⟩
  unfold Close
  omega

/-- Equality of every local view at once, including the absent rows at
    the wall, for arbitrary lags a and either sign of the unit offset. -/
theorem local_view (w : Schedule) {k t u v : Nat} (c : Close k t u v)
    (j a z b : Nat) (hz : z≤1) (hb : b≤1) :
    back (label w k) (k*j+t+z) (k*a+b) = back (label w u) (u*j+v+z) (u*a+b) := by
  obtain ⟨tk,vu,c0,c1,cl⟩ := c
  unfold back
  by_cases ja : j<a
  · obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le (show j+1≤a by omega)
    simp only [Nat.mul_add,Nat.mul_one]
    by_cases he : e=0
    · subst e
      simp only [Nat.mul_zero,Nat.add_zero]
      split
      · rw [ite_eq_left (by omega),show k*j+t+z-(k*j+k+b)=0 by omega,
            show u*j+v+z-(u*j+u+b)=0 by omega]
        simp [label]
      · rw [ite_eq_right (by omega)]
    have hk := Nat.mul_pos (by omega : k>0) (by omega : e>0)
    have hu := Nat.mul_pos (by omega : u>0) (by omega : e>0)
    rw [ite_eq_right (by omega),ite_eq_right (by omega)]
  obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le (show a≤j by omega)
  simp only [Nat.mul_add]
  by_cases low : t+z<b
  · cases e with
    | zero =>
      simp only [Nat.mul_zero,Nat.add_zero]
      rw [ite_eq_right (by omega),ite_eq_right (by omega)]
    | succ d =>
      rw [Nat.mul_succ,Nat.mul_succ,ite_eq_left (by omega),ite_eq_left (by omega),
          show k*a+(k*d+k)+t+z-(k*a+b)=k*d+(k-1) by omega,
          show u*a+(u*d+u)+v+z-(u*a+b)=u*d+(u-1) by omega,
          on_row w (by omega),on_row w (by omega)]
      simp only [show k-1=0 ↔ u-1=0 by omega]
  rw [ite_eq_left (by omega),ite_eq_left (by omega)]
  by_cases high : k+b≤t+z
  · rw [show k*a+k*e+t+z-(k*a+b)=k*(e+1)+0 by rw [Nat.mul_succ];omega,
        show u*a+u*e+v+z-(u*a+b)=u*(e+1)+0 by rw [Nat.mul_succ];omega,
        on_row w (by omega), on_row w (by omega)]
  rw [show k*a+k*e+t+z-(k*a+b)=k*e+(t+z-b) by omega,
      show u*a+u*e+v+z-(u*a+b)=u*e+(v+z-b) by omega,
      on_row w (by omega),on_row w (by omega)]
  simp only [show t+z-b=0 ↔ v+z-b=0 by omega]

theorem same_frame (w : Schedule) {k t u v} (c : Close k t u v)
    (j a b : Nat) (hb : b≤1) :
    frame (label w k) (k*j+t) (k*a+b) = frame (label w u) (u*j+v) (u*a+b) := by
  have one := local_view w c j 0 0 1 (by decide) (by decide)
  have far := local_view w c j a 0 b (by decide) hb
  have last := local_view w c j a 1 b (by decide) hb
  simp only [Nat.add_zero, Nat.mul_zero, Nat.zero_add] at one far
  unfold frame
  rw [on_row w c.1,on_row w c.2.1,one,far,last]
  simp only [c.2.2.1]

/-- Any predicate on the four row labels lifts uniformly from widths
    one to four. No hypothesis on periodicity of the schedule is needed. -/
theorem stretch {w : Schedule} {a b : Nat} (hb : b≤1)
    {P : Frame → Prop} (small : ∀ k, 0<k → k≤4 → ∀ i, P (frame (label w k) i (k*a+b)))
    {k} (hk : 0<k) (i : Nat) : P (frame (label w k) i (k*a+b)) := by
  obtain ⟨u,v,pos,le,c⟩ := reduce_width (Nat.mod_lt i hk)
  have h := same_frame w c (i/k) a b hb
  rw [Nat.div_add_mod] at h
  rw [h]
  exact small u pos le _


def From {α : Type} (f : Nat → α) (p N : Nat) : Prop :=
  ∀ n, N≤n → f (n+p)=f n

theorem repeat_labels {w : Schedule} {m h : Nat} (period : From w h m)
    {k : Nat} (hk : 0<k) : From (label w k) (k*h) (k*m) := by
  intro i low
  have j : m ≤ i/k := (Nat.le_div_iff_mul_le hk).mpr (by rwa [Nat.mul_comm])
  unfold label
  rw [Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ hk,period _ j]

theorem repeat_frame {L : Nat → Nat} {m p q} (period : From L p m)
    (i) (hi : m+q+1≤i) : frame L (i+p) q = frame L i q := by
  have move (n d) (h : m+d≤n) : back L (n+p) d = back L n d := by
    unfold back
    rw [ite_eq_left (by omega),ite_eq_left (by omega),show n+p-d=n-d+p by omega,
        period (n-d) (by omega)]
  unfold frame
  rw [period i (by omega),move i 1 (by omega),move i q (by omega),
      show i+p+1=i+1+p by omega,move (i+1) q (by omega)]

/-- A finite certificate. T is the set of admitted contexts. The
    upper bound includes the first row after all lags become legal. -/
def Sample (w : Schedule) (a b m h : Nat) (T : List Frame) : Prop :=
  ∀ k : Fin 5, 0<k.val → ∀ i : Fin (k.val*m + (k.val*a+b) + 1 + k.val*h),
    frame (label w k.val) i.val (k.val*a+b) ∈ T

noncomputable instance (w : Schedule) (a b m h : Nat) (T : List Frame) :
    Decidable (Sample w a b m h T) := by unfold Sample;infer_instance

theorem sampled {w : Schedule} {a b m h} {T : List Frame}
    (hb : b≤1) (hh : 0<h) (per : From w h m) (sample : Sample w a b m h T)
    {k} (hk : 0<k) (i : Nat) : frame (label w k) i (k*a+b) ∈ T := by
  apply stretch (P:=fun t => t ∈ T) hb _ hk i
  intro u pos le n
  have hp := Nat.mul_pos pos hh
  have f := repeat_labels per pos
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases low : n < u*m+(u*a+b)+1+u*h
    · exact sample ⟨u,by omega⟩ pos ⟨n,low⟩
    have t := repeat_frame (q:=u*a+b) f (n-u*h) (by omega)
    rw [Nat.sub_add_cancel (by omega)] at t
    rw [t]
    exact ih _ (by omega)

end Delay
