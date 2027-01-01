import AlignedExact

namespace Aligned8
open PureGame PureGame.Rigidity Delay Seven Oct
set_option maxHeartbeats 1800000

def row (S : Nat → Prop) (g : Nat → Nat) (n v : Nat) :=
  (∀ s, S s → s≤n → g (n-s)≠v) ∧
  ∀ j, j<v → ∃ s, S s ∧ s≤n ∧ g (n-s)=j

theorem row_exists (S : Nat → Prop) (g : Nat → Nat) (n : Nat) :
    ∃ v, row S g n v := by
  have finite (k : Nat) : ∃ v, ∀ j≤k, g j<v := by
    induction k with
    | zero => exact ⟨g 0+1,fun j h => by rw [show j=0 by omega];omega⟩
    | succ k ih =>
      obtain ⟨v,h⟩ := ih
      refine ⟨max v (g (k+1)+1),fun j hj => ?_⟩
      rcases Nat.eq_or_lt_of_le hj with e|l
      · rw [e];omega
      have := h j (by omega)
      omega
  obtain ⟨w,f⟩ := finite n
  have miss : ∀ s, S s → s≤n → g (n-s)≠w :=
    fun s _ _ => Nat.ne_of_lt (f _ (by omega))
  clear f
  induction w using Nat.strongRecOn with
  | ind w ih =>
    by_cases sub : ∃ v, v<w ∧ ∀ s, S s → s≤n → g (n-s)≠v
    · obtain ⟨v,lt,d⟩ := sub
      exact ih v lt d
    refine ⟨w,miss,fun j hj => ?_⟩
    apply Classical.byContradiction
    intro fail
    exact sub ⟨j,hj,fun s st le e => fail ⟨s,st,le,e⟩⟩

theorem row_congr {S g h n v} (hs : Positive S)
    (eq : ∀ j, j<n → g j=h j) (r : row S g n v) : row S h n v := by
  constructor
  · intro s st l
    have := hs s st
    rw [←eq _ (by omega)]
    exact r.1 _ st l
  intro j lt
  obtain ⟨s,st,sl,a⟩ := r.2 j lt
  have := hs s st
  exact ⟨s,st,sl,(eq _ (by omega)).symm.trans a⟩

def Initial (S : Nat → Prop) (g : Nat → Nat) (n : Nat) :=
  ∀ i, i<n → row S g i (g i)

/-- Total existence under precisely the no-overshoot, positive-move rule. -/
theorem sg_exists {S} (hs : Positive S) : ∃ g, IsSG S g := by
  have pre (n : Nat) : ∃ g, Initial S g n := by
    induction n with
    | zero => exact ⟨fun _ => 0,fun i hi => by omega⟩
    | succ n ih =>
      obtain ⟨g,h⟩ := ih
      obtain ⟨v,r⟩ := row_exists S g n
      let J := fun m => if m=n then v else g m
      have eq (j) (lt : j<n) : g j=J j := by simp [J,Nat.ne_of_lt lt]
      refine ⟨J,fun i hi => ?_⟩
      by_cases e : i=n
      · subst i
        rw [show J n=v by simp [J]]
        exact row_congr hs eq r
      rw [←eq i (by omega)]
      exact row_congr hs (fun j l => eq j (by omega)) (h i (by omega))
  let F := fun n => Classical.choose (pre (n+1))
  have f (n : Nat) : Initial S (F n) (n+1) := Classical.choose_spec (pre (n+1))
  let g := fun n => F n n
  have agree (j n : Nat) (le : j≤n) : F n j=g j := by
    induction j using Nat.strongRecOn generalizing n with
    | ind j ih =>
      have a : row S g j (F n j) :=
        row_congr hs (fun i l => ih i l n (by omega)) (f n j (by omega))
      have b : row S g j (g j) :=
        row_congr hs (fun i l => ih i l j (by omega)) (f j j (by omega))
      rcases Nat.lt_trichotomy (F n j) (g j) with l|e|l
      · obtain ⟨s,st,sl,t⟩ := b.2 _ l
        exact False.elim (a.1 s st sl t)
      · exact e
      obtain ⟨s,st,sl,t⟩ := a.2 _ l
      exact False.elim (b.1 s st sl t)
  exact ⟨g,fun n => row_congr hs (fun i l => agree i n (by omega)) (f n n (by omega))⟩

def steps (a b : Nat) : List Nat :=
  [2,3,5,8,10,13*a-4,13*b+2,13*(a+b)-4]

def exactPeriod (a b : Nat) := if 2*a ∣ b then 26*a else 13*(2*a+3*b)

theorem outcome {g} (ls : Losses g 7) :
    Pure (fun n => g n=0) 13 ∧ Least (fun n => g n=0) 13 := by
  have win : Pure (fun n => g n=0) 13 :=
    ⟨by decide,fun n => propext (by change g (n+13)=0 ↔ g n=0; rw [ls,ls];omega)⟩
  refine ⟨win,⟨win.1,0,fun n _ => win.2 n⟩,?_⟩
  rintro d ⟨hd,N,per⟩
  have zero := (per (13*N) (by omega)).mpr ((ls _).mpr (.inl (by omega)))
  have one := (per (13*N+1) (by omega)).mpr ((ls _).mpr (.inr (.inl (by omega))))
  change g (13*N+d)=0 at zero
  change g (13*N+1+d)=0 at one
  rw [ls] at zero one
  omega

theorem family {a b : Nat} (ha : 1≤a) (hb : 1≤b) :
    let T := steps a b
    let M := 13*(a+b)-4
    T.Nodup ∧ T.length=8 ∧ M∈T ∧ (∀ s ∈ T, 0<s ∧ s≤M) ∧
    ∃ g, IsSG (Delay.mem T) g ∧ (∀ f, IsSG (Delay.mem T) f → f=g) ∧
      Losses g 7 ∧ Pure (fun n => g n=0) 13 ∧ Least (fun n => g n=0) 13 ∧
      Spec g (exactPeriod a b) 0 ∧ exactPeriod a b + 1 ≤ 3*M := by
  let T := steps a b
  have R : rule (Delay.mem T) a b :=
    ⟨ha,hb,fun s => by simp [Delay.mem,T,steps,ten];omega⟩
  have hs := (basic R).1
  obtain ⟨g,sg⟩ := sg_exists hs
  obtain ⟨ls,per⟩ := formula R sg
  have size : ∀ s∈T, 0<s ∧ s≤13*(a+b)-4 := by
    intro s h
    simp [T,steps] at h
    omega
  refine ⟨?_,rfl,by simp [steps],size,g,sg,fun f e => unique hs e sg,
    ls,(outcome ls).1,(outcome ls).2,per,(linear R sg per.1 (fun s ss => (size s ss).2)).2⟩
  simp [steps]
  omega
end Aligned8
