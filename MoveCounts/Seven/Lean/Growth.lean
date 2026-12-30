import Six

namespace Delay
open PureGame

theorem square {n : Nat} (h : 4≤n) : n*n ≤ 2^n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hn : 4≤n
    · specialize ih hn
      have t := Nat.mul_le_mul_right n hn
      rw [Nat.pow_succ,Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul]
      omega
    rw [show n=3 by omega]
    decide

/-- An explicit integer cutoff, with no asymptotic assumptions. -/
theorem slower {M p c : Nat} (hc : 0<c) (big : c*(4*c+8)≤M)
    (bound : p=13 ∨ p≤2*M+8) : p^c<2^M := by
  let j := M/c
  have hj : 4*c+8≤j := (Nat.le_div_iff_mul_le hc).mpr (by rwa [Nat.mul_comm])
  have u : M<c*(j+1) := by
    have e := Nat.mod_add_div M c
    have r := Nat.mod_lt M hc
    unfold j
    rw [Nat.mul_succ]
    omega
  have t := Nat.mul_le_mul_right j hj
  rw [Nat.add_mul,Nat.mul_assoc] at t
  rw [Nat.mul_succ] at u
  have v : p<j*j := by
    have := Nat.le_mul_of_pos_right c (by omega : 0<j)
    omega
  have e : j*c≤M := by
    rw [Nat.mul_comm]
    exact Nat.mul_div_le M c
  calc
    p^c < (2^j)^c := Nat.pow_lt_pow_left (Nat.lt_of_lt_of_le v (square (by omega))) (by omega)
    _ = 2^(j*c) := (Nat.pow_mul _ _ _).symm
    _ ≤ 2^M := Nat.pow_le_pow_right (by decide) e

theorem barriers {S g M p c} (hs : Positive S) (hg : IsSG S g)
    (m : ∀ s, S s → s≤M) (hp : Pure (fun n => g n=0) 13)
    (l : Least (fun n => g n=0) 13) (lp : Least g p)
    (hc : 0<c) (big : c*(4*c+8)≤M) (fast : 2^M ≤ p^c) :
    ¬ AtMostSix S ∧ ∃ n, 5≤g n := by
  have no (q) (t : Tail g q) (b : q=13 ∨ q≤2*M+8) : False :=
    Nat.not_lt_of_le (Nat.le_trans fast (Nat.pow_le_pow_left (lp.2 q t) c)) (slower hc big b)
  constructor
  · intro small
    obtain ⟨q,_,s,b,_⟩ := six_bound (six small hs hg hp l) m
    exact no q s.1.1 b
  apply Classical.byContradiction
  intro h
  have cap : ∀ i, g i≤4 := fun i => by have : ¬ 5 ≤ g i := fun e => h ⟨i,e⟩;omega
  obtain ⟨q,t,b⟩ := low_bound hs hg hp cap m
  exact no q t b

/-- The same quantifier order as in the fixed-word question. -/
def Hides (W : Nat → Prop) (k c : Nat) : Prop :=
  0<c ∧ Pure W 13 ∧ Least W 13 ∧
  ∀ N : Nat, ∃ (S : List Nat) (g : Nat → Nat) (M p : Nat),
    N≤M ∧ M ∈ S ∧ S.Nodup ∧ S.length=k ∧
    (∀ s ∈ S, 0<s ∧ s≤M) ∧ IsSG (mem S) g ∧
    (fun i => g i=0)=W ∧ Pure g p ∧ Least g p ∧ 2^M ≤ p^c

theorem seven {W k c} (h : Hides W k c) : 7≤k := by
  obtain ⟨pos,pw,lw,ex⟩ := h
  obtain ⟨S,g,M,p,b,_,_,len,m,sg,eq,_,l,fast⟩ := ex (c*(4*c+8))
  rw [← eq] at pw lw
  have a := barriers (fun s hs => (m s hs).1) sg (fun s hs => (m s hs).2) pw lw l pos b fast
  have : ¬ k≤6 := fun e => a.1 ⟨S,by omega,fun _ => Iff.rfl⟩
  omega

theorem lower_height {c H : Nat} (hc : 0<c)
    (all : ∀ N : Nat, ∃ (S : Nat → Prop) (g : Nat → Nat) (M p : Nat),
      N≤M ∧ Positive S ∧ (∀ s, S s → s≤M) ∧ IsSG S g ∧
      Pure (fun n => g n=0) 13 ∧ (∀ i, g i≤H) ∧ Least g p ∧ 2^M ≤ p^c) : 5≤H := by
  obtain ⟨S,g,M,p,b,hs,m,hg,hp,cap,l,rate⟩ := all (c*(4*c+8))
  by_cases e : 5≤H
  · exact e
  obtain ⟨q,t,bq⟩ := low_bound hs hg hp (fun i => Nat.le_trans (cap i) (by omega)) m
  exact False.elim (Nat.not_lt_of_le
    (Nat.le_trans rate (Nat.pow_le_pow_left (l.2 q t) c)) (slower hc b bq))

theorem sharp {k} (hk : 2≤k) : let M := 13*k-4
    let S := M :: ten
    S.Nodup ∧ S.length=6 ∧ M ∈ S ∧ (∀ s ∈ S, 0<s ∧ s≤M) ∧
    IsSG (mem S) (Flip.g k) ∧ (∀ n, Flip.g k n ≤ 4) ∧
    (∀ n, Flip.g k n=0 ↔ n%13=0 ∨ n%13=1 ∨ n%13=7) ∧
    Pure (fun n => Flip.g k n=0) 13 ∧ Least (fun n => Flip.g k n=0) 13 ∧
    Spec (Flip.g k) (2*M+8) 0 := by
  have hk' : 0<k := by omega
  have z := (Flip.data hk').2
  have y : Pure (fun n => Flip.g k n=0) 13 := by
    refine ⟨by decide,fun n => propext ?_⟩
    change Flip.g k (n+13)=0 ↔ Flip.g k n=0
    rw [z,z,Nat.add_mod_right]
  dsimp only
  refine ⟨?_,rfl,List.mem_cons_self,?_,?_,(Flip.data hk').1,z,y,?_,?_⟩
  · exact List.nodup_cons.mpr ⟨by simp [ten];omega,by decide⟩
  · intro s sm; simp [ten] at sm;omega
  · have e : mem ((13*k-4)::ten) = rule ten (13*k-4) := by
      funext s
      simp [mem,rule,or_comm]
    rw [e]
    exact Flip.mex hk'
  · refine ⟨⟨y.1,0,fun n _ => y.2 n⟩,?_⟩
    rintro d ⟨pos,N,h⟩
    have v : Flip.g k (13*N+d)=0 := (h (13*N) (by omega)).mpr ((z _).mpr (by omega))
    have u : Flip.g k (13*N+1+d)=0 := (h (13*N+1) (by omega)).mpr ((z _).mpr (by omega))
    rw [z] at v u
    omega
  · rw [show 2*(13*k-4)+8=26*k by omega];exact Flip.spec hk'

end Delay
