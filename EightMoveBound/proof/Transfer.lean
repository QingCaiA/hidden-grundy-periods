import BinaryCut
import TwinPeriod
import Few
import Solo
import Sharp
noncomputable section

/-! Member and Feasible retain the quantifiers from the original height result.
    The period is forced without a table-specific alignment certificate. -/
namespace PureExp
def mem (L : List Nat) (s : Nat) := s ∈ L
end PureExp

namespace Height13
open G13 PureExp
set_option maxRecDepth 100000
set_option maxHeartbeats 32000000
set_option exponentiation.threshold 50000

def image (B : Nat) (ds : List Nat) (T : List Nat) :=
  T.flatMap fun t => ds.map fun d => B*t-d

theorem rule_eq (B : Nat) (ds F T : List Nat) :
    mem (image B ds T ++ F) = Ports.moves B F ds (mem T) := by
  funext s
  apply propext
  simp only [mem,image,List.mem_append,List.mem_flatMap,List.mem_map,Ports.moves]
  rw [or_comm]
  simp only [eq_comm]

theorem growth {M c n : Nat} (hc : 0<c) (hn : 2≤n) (b : M≤c*n) :
    2^M ≤ (c*n*2^n)^c := by
  have a : 2^n ≤ c*n*2^n := Nat.le_mul_of_pos_left _ (Nat.mul_pos hc (by omega))
  calc
    2^M ≤ 2^(n*c) := Nat.pow_le_pow_right (by decide) (by rwa [Nat.mul_comm])
    _ = (2^n)^c := Nat.pow_mul _ _ _
    _ ≤ (c*n*2^n)^c := Nat.pow_le_pow_left a c

/-- Concrete witness with height attained, measured at the actual maximum.
    Period minimality compares every positive tail shift, including late ones. -/
def Member (W : Nat → Prop) (S : List Nat) (g : Nat → Nat) (k H i M p c : Nat) : Prop :=
  S.Nodup ∧ S.length=k ∧ M ∈ S ∧ (∀ s ∈ S, 0<s ∧ s≤M) ∧
  PureGame.IsSG (mem S) g ∧ (∀ f, PureGame.IsSG (mem S) f → f=g) ∧
  (fun j => g j=0)=W ∧ (∀ j, g j≤H) ∧ g i=H ∧
  PureGame.Pure g p ∧ PureGame.Least g p ∧
  (∀ d N, Rep g d N ↔ 0<d ∧ p ∣ d) ∧ 2^M ≤ p^c

open PureGame
/-- Fix the entire word and the three numerical budgets first. -/
def Feasible (W : Nat → Prop) (k H c : Nat) : Prop :=
  0<c ∧ Pure W 13 ∧ Least W 13 ∧
  ∀ N : Nat, ∃ (S : List Nat) (g : Nat → Nat) (M p : Nat),
    N≤M ∧ M ∈ S ∧ S.Nodup ∧ S.length=k ∧
    (∀ s ∈ S, 0<s ∧ s≤M) ∧ IsSG (PureExp.mem S) g ∧
    (fun i => g i=0)=W ∧ (∀ i, g i≤H) ∧ Pure g p ∧ Least g p ∧ 2^M ≤ p^c

theorem realize {W k H c} (hc : 0<c) (pw : Pure W 13) (lw : Least W 13)
    (all : ∀ N : Nat, ∃ S g i M p, N≤M ∧ Member W S g k H i M p c) : Feasible W k H c := by
  refine ⟨hc,pw,lw,?_⟩
  intro N
  obtain ⟨S,g,i,M,p,b,nd,len,m,bd,sg,_,z,cap,_,u,l,_,f⟩ := all N
  exact ⟨S,g,M,p,b,m,nd,len,bd,sg,z,cap,u,l,f⟩


end Height13

namespace Twin
open G13 PureExp Height13
set_option maxRecDepth 50000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 50000

def source (n : Nat) := Counter.loss (moves n)

theorem source_out {n : Nat} (hn : 2≤n) : Out (mem (moves n)) (source n) := by
  have c := Counter.plays (positive hn)
  intro i
  unfold source
  rw [c]
  apply not_congr
  constructor
  · rintro ⟨j,t,m,e,v⟩
    exact ⟨t,j,m,by omega,v⟩
  · rintro ⟨t,j,m,e,v⟩
    exact ⟨j,t,m,by omega,v⟩

theorem contains_one (n : Nat) : mem (moves n) 1 :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)

theorem block_spec {p : Bits} {w : Table} {L B u e : Nat} (src : Counter.Exact p L)
    (large : 2<L) (eq : e+1+u=B)
    (last : ∀ x y, w x e=w y e → x=y)
    (rest : ∀ x y, ∀ j : Fin B, e<j.val → w x j.val=w y j.val) :
    let g := encode B w p
    PureGame.Pure g (B*L) ∧ PureGame.Least g (B*L) ∧
    ∀ d N, Rep g d N ↔ 0<d ∧ B*L ∣ d := by
  let g := encode B w p
  have hb : 0<B := by omega
  have spec (d N : Nat) : Rep g d N ↔ ∃ q, d=B*q ∧ Rep p q ((N+u)/B) := by
    apply BinaryCut.transfer eq last rest
    intro h
    exact Nat.not_le_of_gt large (Nat.le_of_dvd (by decide) (src.2.2 2 ⟨_,h.2⟩))
  have t : Rep g (B*L) 0 := (spec _ _).mpr ⟨_,rfl,src.1,fun i _ => src.2.1 i⟩
  have a : PureGame.Pure g (B*L) := ⟨t.1,fun i => t.2 _ (Nat.zero_le _)⟩
  have b (d) (h : PureGame.Tail g d) : B*L ∣ d := by
    obtain ⟨hd,N,h⟩ := h
    obtain ⟨q,rfl,_,x⟩ := (spec d N).mp ⟨hd,h⟩
    obtain ⟨k,y⟩ := src.2.2 q ⟨_,x⟩
    exact ⟨k,by rw [y,Nat.mul_assoc B]⟩
  refine ⟨a,⟨⟨t.1,0,t.2⟩, fun d hd => Nat.le_of_dvd hd.1 (b d hd)⟩,?_⟩
  intro d N
  constructor
  · exact fun h => ⟨h.1,b d ⟨h.1,N,h.2⟩⟩
  rintro ⟨hd,⟨k,rfl⟩⟩
  refine ⟨hd,fun i _ => ?_⟩
  change g (i+B*L*k)=g i
  clear hd
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ,← Nat.add_assoc,a.2,ih]

theorem certify {B u e n H i : Nat} {w : Table} {F ds : List Nat} {W : Nat → Prop}
    (hn : 2≤n) (cert : Ports.Test B H F ds w) (z : ∀ p j, encode B w p j=0 ↔ W j)
    (peak : i<B) (atPeak : w true i=H) (eq : e+1+u=B)
    (last : ∀ x y, w x e=w y e → x=y)
    (rest : ∀ x y, ∀ j : Fin B, e<j.val → w x j.val=w y j.val)
    {L : List Nat} {k M : Nat} (nd : L.Nodup) (len : L.length=k) (mx : M ∈ L)
    (bd : ∀ s ∈ L, 0<s ∧ s≤M) (cap : M≤B*134*n)
    (rl : mem L = Ports.moves B F ds (mem (moves n))) :
    Member W L (encode B w (source n)) k H i M (B*134*n*2^n) (B*134) := by
  have sg := Ports.bridge cert (T:=mem (moves n)) (positive hn) (contains_one n) (source_out hn)
  rw [←rl] at sg
  have pos : PureGame.Positive (mem L) := fun s hs => (bd s hs).1
  have spec := block_spec (p:=source n) (L:=134*n*2^n) (outcome hn)
    (Nat.lt_of_lt_of_le (show 2 < 134*n by omega)
      (Nat.le_mul_of_pos_right _ (by exact Nat.pow_pos (by decide)))) eq last rest
  rw [←Nat.mul_assoc B (134*n),←Nat.mul_assoc B] at spec
  refine ⟨nd,len,mx,bd,sg,fun _ f => PureGame.unique pos f sg,
    funext (fun j => propext (z _ _)),Ports.value_bound cert _,?_,
    spec.1,spec.2.1,spec.2.2,growth (Nat.mul_pos cert.width (by decide)) hn cap⟩
  have zero : source n 0=true := by
    apply (source_out hn _).mpr
    rintro ⟨t,j,m,a,_⟩
    have := positive hn _ m
    omega
  unfold encode
  rw [Nat.div_eq_of_lt peak,Nat.mod_eq_of_lt peak,zero,atPeak]

end Twin
