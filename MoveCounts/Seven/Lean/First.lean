import Budget

namespace Seven
open PureGame PureGame.Rigidity Delay Height13

theorem first {S g a} (B : Board S g) (ha : Nine S a)
    (sub : ∀ x ∈ ten, S x) (ne : g≠Flip.g a) :
    ∃ x y t, S t ∧ x+t=y ∧ t ∉ ten ∧ t≠13*a-4 ∧ Flip.g a x=Flip.g a y ∧
      ∀ m, m<y → g m=Flip.g a m := by
  have small : ∀ t, rule ten (13*a-4) t → S t :=
    fun t h => h.elim (sub t) (fun e => e.symm ▸ ha.2.1)
  have f := Flip.mex ha.1
  have ex : ∃ n, g n≠Flip.g a n := by
    apply Classical.byContradiction
    exact fun no => ne (funext fun n => Classical.byContradiction fun h => no ⟨n,h⟩)
  obtain ⟨n,hn⟩ := ex
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases e : ∃ m, m<n ∧ g m≠Flip.g a m
    · obtain ⟨m,lt,h⟩ := e
      exact ih m lt h
    have pre (m : Nat) (lt : m<n) : g m=Flip.g a m :=
      Classical.byContradiction fun h => e ⟨m,lt,h⟩
    rcases Nat.lt_or_gt_of_ne hn with lt|lt
    · obtain ⟨s,ss,sn,h⟩ := (f n).2 _ lt
      have sm := small s ss
      have := B.pos _ sm
      exact False.elim ((B.mex n).1 s sm sn ((pre _ (by omega)).trans h))
    obtain ⟨t,st,tn,h⟩ := (B.mex n).2 _ lt
    have := B.pos _ st
    rw [pre _ (by omega)] at h
    have bad := fun ht => (f n).1 t ht tn h
    exact ⟨n-t,n,t,st,by omega,fun i => bad (.inl i),fun i => bad (.inr i),h,pre⟩

set_option maxHeartbeats 3000000

theorem live_conflict {a x y t : Nat} (safe : t%13 ∉ [0,1,6,7,12])
    (xy : x+t=y) (eq : Flip.g a x=Flip.g a y) : Live (x%13) ∧ Live (y%13) := by
  have cert : ∀ u : Fin 3, u.val≠0 → ∀ v : Fin 3, v.val≠0 →
      ∀ r c : Fin 13, (c.val+13-r.val)%13 ∈ R7 →
        Flip.V u.val r.val=Flip.V v.val c.val →
          (r.val=6 ∨ r.val=8 ∨ r.val=10 ∨ r.val=12) ∧
          (c.val=6 ∨ c.val=8 ∨ c.val=10 ∨ c.val=12) := by decide +kernel
  have range (i : Nat) : label Flip.w a i<3 ∧ label Flip.w a i≠0 := by
    unfold label Flip.w
    split <;> decide
  simp only [List.mem_cons,List.not_mem_nil] at safe
  have mod : (y%13+13-x%13)%13 ∈ R7 := by simp [R7];omega
  exact cert ⟨_,(range (x/13)).1⟩ (range _).2 ⟨_,(range (y/13)).1⟩
    (range _).2 ⟨x%13,by omega⟩ ⟨y%13,by omega⟩ mod eq

def phase (a i : Nat) := if i/a%2=0 then 3 else 4

theorem bits (a i : Nat) : phase a i=3 ∨ phase a i=4 := by
  unfold phase
  split <;> decide

theorem start {a i : Nat} (lt : i<a) : phase a i=3 := by
  simp [phase,Nat.div_eq_of_lt lt]

theorem swap {a : Nat} (pos : 0<a) (i : Nat) :
    phase a (i+a)=7-phase a i := by
  unfold phase
  rw [Nat.add_div_right _ pos]
  split <;> split <;> omega

theorem read (a i r : Nat) (hr : Live r) :
    Flip.g a (13*i+r)=if r=6 ∨ r=10 then phase a i else 7-phase a i := by
  unfold Flip.g
  rw [index _ _ (by unfold Live at hr;omega)]
  unfold label Flip.w phase
  rcases hr with h|h|h|h <;> subst r <;> split <;> rfl

theorem reverse {a i r : Nat} (pos : 0<a) (hr : Live r) :
    Flip.g a (13*(i+a)+r)=7-Flip.g a (13*i+r) := by
  rw [read _ _ _ hr,read _ _ _ hr,swap pos]
  split <;> rfl

theorem early {S g a i j r c t} (B : Board S g) (pos : 0<a) (st : S t)
    (hr : Live r) (hc : Live c) (xy : 13*i+r+t=13*j+c)
    (eq : Flip.g a (13*i+r)=Flip.g a (13*j+c))
    (pre : ∀ m, m<13*j+c → g m=Flip.g a m) : i<a := by
  by_cases lt : i<a
  · exact lt
  have := B.pos t st
  have ge : a≤j := by unfold Live at hr hc;omega
  have h : 13*(i-a)+r+t=13*(j-a)+c := by omega
  have ne := along B.mex st h
  rw [pre _ (by omega),pre _ (by omega)] at ne
  have e1 := reverse (i:=i-a) pos hr
  have e2 := reverse (i:=j-a) pos hc
  rw [Nat.sub_add_cancel (by omega)] at e1 e2
  have := (Flip.data pos).1 (13*(i-a)+r)
  have := (Flip.data pos).1 (13*(j-a)+c)
  omega

end Seven
