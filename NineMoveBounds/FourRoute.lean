import SevenCount
namespace PhaseCount
open PureGame PureGame.Rigidity Delay
set_option maxHeartbeats 2400000
variable {S : Nat → Prop} {g : Nat → Nat} {n m s v M : Nat} {front : Bool}

def hot (n : Nat) := n%13=5 ∨ n%13=12
def hue (v : Nat) := v=2 ∨ 4≤v
def trit (v : Nat) := if v=2 then 0 else if v=4 then 1 else 2
def two (S : Nat → Prop) (r : Nat) := ∃ a b, ∀ s, S s → s%13=r → s=a ∨ s=b
def side (front : Bool) (n : Nat) := n%13=(if front then 5 else 12)
def dir (front : Bool) := if front then 6 else 7

structure PairGame (S : Nat → Prop) (g : Nat → Nat) (M : Nat) (front : Bool) : Prop where
  sg : IsSG S g
  steps : ∀ s, S s → 0<s ∧ s≤M
  six : S 6
  safe : Avoids S [0,1,3,4,9,10,12]
  tab : ∀ n, min (g n) 4 ∈ P4 (n%13)
  few : two S (dir front)

namespace PairGame
variable (D : PairGame S g M front)
include D

theorem fixed (h : ¬hot n) : g n = get block4 (n%13) := by
  have t := D.tab n
  unfold hot at h
  simp [P4,h] at t
  have table : ∀ r : Fin 13, get block4 r.val < 4 := by decide +kernel
  have bound : get block4 (n%13) < 4 := table ⟨_,by omega⟩
  omega

theorem active (h : hot n) : hue (g n) := by
  have t := D.tab n
  unfold hot at h
  simp [P4,h] at t
  unfold hue
  omega

theorem route (h : hot n) (c : hue v) (lt : v < g n) :
    ∃ s, S s ∧ s≤n ∧ hot (n-s) ∧ g (n-s)=v := by
  obtain ⟨s,a,b,e⟩ := (D.sg n).2 v lt
  refine ⟨s,a,b,?_,e⟩
  apply Classical.byContradiction
  intro no
  rw [D.fixed no] at e
  have test : ∀ k : Fin 13, hue (get block4 k.val) →
      k.val=5 ∨ k.val=8 ∨ k.val=9 ∨ k.val=12 := by unfold hue;decide +kernel
  have u : (n-s)%13=5 ∨ (n-s)%13=8 ∨ (n-s)%13=9 ∨ (n-s)%13=12 :=
    test ⟨_,by omega⟩ (e.symm ▸ c)
  have := D.safe s a
  simp only [List.mem_cons,List.not_mem_nil] at this
  unfold hot at h no
  omega

theorem crossing (t : S s) (l : s≤n) (h : hot n) (k : hot (n-s)) :
    (side front n → s%13=dir front) ∧ (side front n ∨ side front (n-s)) := by
  have := D.safe s t
  simp only [List.mem_cons,List.not_mem_nil] at this
  unfold hot at h k
  cases front <;> simp [side,dir] <;> omega

theorem twoValues (h : hot n) (r : side front n) (big : 5≤g n)
    (t : S s) (l : s≤n) (k : hot (n-s)) : g (n-s)=2 ∨ g (n-s)=4 := by
  obtain ⟨a,aa,al,ha,ea⟩ := D.route h (v:=2) (by unfold hue;decide) (by omega)
  obtain ⟨b,bb,bl,hb,eb⟩ := D.route h (v:=4) (by unfold hue;decide) (by omega)
  obtain ⟨u,v,f⟩ := D.few
  have fa := f a aa ((D.crossing aa al h ha).1 r)
  have fb := f b bb ((D.crossing bb bl h hb).1 r)
  have fs := f s t ((D.crossing t l h k).1 r)
  have ne : a≠b := by rintro rfl;omega
  rcases (show s=a ∨ s=b by omega) with rfl|rfl
  · exact .inl ea
  · exact .inr eb

theorem cap (h : hot n) (r : side front n) : g n ≤ 5 := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨s,t,l,k,e⟩ := D.route h (v:=5) (by unfold hue;decide) (by omega)
  have := D.twoValues h r (by omega) t l k
  omega

/-- If both old windows have the same ternary observations, the next
    genuine value cannot increase. Only the preceding M entries are needed. -/
theorem nextNo (r : n%13=m%13) (ready : M≤n ∧ M≤m)
    (seen : ∀ s, S s → hot (m-s) → trit (g (n-s)) = trit (g (m-s))) :
    ¬ g n < g m := by
  intro lt
  have h : hot n := by
    apply Classical.byContradiction
    intro no
    have no' : ¬ hot m := by unfold hot at *;omega
    rw [D.fixed no,D.fixed no',r] at lt
    omega
  have hm : hot m := by unfold hot at *;omega
  obtain ⟨s,t,l,k,e⟩ := D.route hm (D.active h) lt
  have size := D.steps s t
  have sn : s≤n := by omega
  have kn : hot (n-s) := by unfold hot at *;omega
  have ne := (D.sg n).1 s t sn
  have z := seen s t k
  rw [e] at z
  have col := (D.crossing t l hm k).2
  have a := D.active h
  have b := D.active kn
  rcases col with left|right
  · have lim := D.cap hm left
    unfold hue at a b
    unfold trit at z
    repeat' first | omega | split at z
  have c := D.cap k right
  have d := D.cap kn (by unfold side at *;omega)
  unfold hue at a b
  unfold trit at z
  repeat' first | omega | split at z

end PairGame
end PhaseCount
