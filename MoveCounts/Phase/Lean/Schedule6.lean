import SixCore
namespace ZSix.Schedule
set_option maxHeartbeats 1600000
variable {a r b i d : Nat}
def x (a r i : Nat) :=
  if a=1 then i=0 ∨ r<i else if r<a then i%(a+r+1)<a
  else i<a ∨ (a+r+1≤i ∧ i%(a+r+1)≤r)
def y (a r i : Nat) := max a (r+1)≤i%(a+r+1) ∧ i%(a+r+1)<a+r
def z (a r i : Nat) :=
  if a=1 then i<r else i%(a+r+1)<r ∧ (r<a ∨ i<a+r+1 ∨ r<i%(a+r+1)+a)
def w (a r i : Nat) :=
  if a=1 then r≤i else if r<a then r≤i%(a+r+1) ∧ i%(a+r+1)<a+r
  else r≤i%(a+r+1) ∨ (a+r+1≤i ∧ i%(a+r+1)+a<r)

theorem move {L} (p : 0<L) (h : d≤i) :
    (i-d)%L+d%L=i%L ∨ (i-d)%L+d%L=i%L+L := by
  have e : ((i-d)%L+d%L)%L=i%L := by rw [← Nat.add_mod,Nat.sub_add_cancel h]
  have := Nat.mod_lt (i-d) p;have := Nat.mod_lt d p
  by_cases l : (i-d)%L+d%L<L
  · left;rwa [Nat.mod_eq_of_lt l] at e
  rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega : (i-d)%L+d%L-L<L)] at e
  right;omega

theorem step {L} (p : d<L) (i) :
    i<d ∨ (i-d)%L+d=i%L ∨ (i-d)%L+d=i%L+L := by
  by_cases h : d≤i
  · right;have := move (L:=L) (by omega) h
    rwa [Nat.mod_eq_of_lt p] at this
  omega

theorem early {L n : Nat} : L≤n ∨ n%L=n := by
  by_cases h : n<L
  · exact .inr (Nat.mod_eq_of_lt h)
  omega
theorem nextBlock {L n : Nat} : n<L ∨ L+L≤n ∨ n%L=n-L := by
  by_cases h : L≤n ∧ n<L+L
  · right;right;rw [Nat.mod_eq_sub_mod h.1,Nat.mod_eq_of_lt (by omega)]
  omega

theorem singleX (pa : 0<a) (pr : 0<r) (i) : x a r i ↔
    ¬((a≤i ∧ z a r (i-a)) ∨ (1≤i ∧ y a r (i-1))) := by
  have e := step (show a<a+r+1 by omega) i
  have f := step (show 1<a+r+1 by omega) i
  have t := Nat.mod_lt i (show 0<a+r+1 by omega)
  have u := Nat.mod_lt (i-a) (show 0<a+r+1 by omega)
  have v := Nat.mod_lt (i-1) (show 0<a+r+1 by omega)
  have := early (L:=a+r+1) (n:=i)
  have := nextBlock (L:=a+r+1) (n:=i)
  unfold x z y
  split <;> try split
  all_goals omega

theorem singleY (pa : 0<a) (pr : 0<r) (i) : y a r i ↔
    ¬(x a r i ∨ (a≤i ∧ w a r (i-a)) ∨ (1≤i ∧ z a r (i-1))) := by
  have e := step (show a<a+r+1 by omega) i
  have f := step (show 1<a+r+1 by omega) i
  have t := Nat.mod_lt i (show 0<a+r+1 by omega)
  have u := Nat.mod_lt (i-a) (show 0<a+r+1 by omega)
  have v := Nat.mod_lt (i-1) (show 0<a+r+1 by omega)
  have := early (L:=a+r+1) (n:=i)
  have := nextBlock (L:=a+r+1) (n:=i)
  unfold x z y w
  split <;> try split
  all_goals omega

theorem singleZ (pa : 0<a) (pr : 0<r) (i) : z a r i ↔
    ¬(y a r i ∨ (1≤i ∧ w a r (i-1)) ∨ (r≤i ∧ x a r (i-r))) := by
  have e := step (show r<a+r+1 by omega) i
  have f := step (show 1<a+r+1 by omega) i
  have t := Nat.mod_lt i (show 0<a+r+1 by omega)
  have u := Nat.mod_lt (i-r) (show 0<a+r+1 by omega)
  have v := Nat.mod_lt (i-1) (show 0<a+r+1 by omega)
  have := early (L:=a+r+1) (n:=i)
  have := nextBlock (L:=a+r+1) (n:=i)
  unfold x z y w
  split <;> try split
  all_goals omega

theorem singleW (pa : 0<a) (pr : 0<r) (i) : w a r i ↔
    ¬(z a r i ∨ (r≤i ∧ y a r (i-r))) := by
  have e := step (show r<a+r+1 by omega) i
  have t := Nat.mod_lt i (show 0<a+r+1 by omega)
  have u := Nat.mod_lt (i-r) (show 0<a+r+1 by omega)
  have := early (L:=a+r+1) (n:=i)
  unfold z y w
  split <;> try split
  all_goals omega

def Fit (a r b : Nat) := a=1 ∨ b%(a+r+1)=r+1 ∨ b%(a+r+1)=r

theorem extra (pa : 0<a) (pr : 0<r) (rb : r<b) (h : Fit a r b) (le : b≤i) :
    (z a r i → ¬x a r (i-b)) ∧ (w a r i → ¬y a r (i-b)) := by
  have e := move (L:=a+r+1) (by omega) le
  have t := Nat.mod_lt i (show 0<a+r+1 by omega)
  have u := Nat.mod_lt (i-b) (show 0<a+r+1 by omega)
  have := early (L:=a+r+1) (n:=i)
  have := early (L:=a+r+1) (n:=i-b)
  unfold x z y w
  unfold Fit at h
  split <;> try split
  all_goals omega

theorem align (pa : 0<a) (pr : 0<r) (rb : r<b)
    (nw : ∀ d, 2≤d → d≤a → (d≤r ∨ d=2) → ¬w a r (b-d)) :
    Fit a r b ∨ (2≤r ∧ r<a ∧ b%(a+r+1)=r-1) := by
  have t := Nat.mod_lt b (show 0<a+r+1 by omega)
  have cut (d) (lo : 2≤d) (hi : d≤a) (mid : d≤r ∨ d=2) :
      ¬w a r (b-d) ∧ ((b-d)%(a+r+1)+d=b%(a+r+1) ∨
        (b-d)%(a+r+1)+d=b%(a+r+1)+(a+r+1)) ∧ (b-d)%(a+r+1)<a+r+1 := by
    have st := step (show d<a+r+1 by omega) b
    exact ⟨nw d lo hi mid,by omega,Nat.mod_lt _ (by omega)⟩
  unfold Fit
  by_cases aa : a=1
  · omega
  obtain ⟨u,v,y⟩ := cut 2 (by decide) (by omega) (by omega)
  unfold w at u;rw [ite_eq_right aa] at u
  let m := b%(a+r+1)
  have h : m≤r+1 := by unfold m;split at u <;> omega
  by_cases e : r≤m
  · unfold m at *;omega
  by_cases small : r<a
  · by_cases d : m+2≤r
    · obtain ⟨g,j,k⟩ := cut (m+2) (by omega) (by omega) (by omega)
      unfold w at g;rw [ite_eq_right aa,ite_eq_left small] at g
      unfold m at *;omega
    rw [ite_eq_left small] at u
    unfold m at *;omega
  by_cases am : a≤m
  · obtain ⟨g,j,k⟩ := cut a (by omega) (by omega) (by omega)
    unfold w at g;rw [ite_eq_right aa,ite_eq_right small] at g
    have early' := early (L:=a+r+1) (n:=b-a)
    unfold m at *;omega
  by_cases mm : m=0
  · rw [ite_eq_right small] at u;unfold m at *;omega
  obtain ⟨g,j,k⟩ := cut (m+1) (by omega) (by omega) (by omega)
  unfold w at g;rw [ite_eq_right aa,ite_eq_right small] at g
  unfold m at *;omega
end ZSix.Schedule
