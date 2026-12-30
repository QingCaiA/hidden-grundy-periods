import Budget
import TwinInverse
import Families

namespace FewCost
open R16 Height13.Few
set_option maxRecDepth 60000
set_option maxHeartbeats 10000000

def FullSrc (p : Bits) (k M : Nat) :=
  ∃ T : Rule, Pos T ∧ T 1 ∧ size T k M ∧ Out T p
def FullDst (p : Bits) (k M : Nat) :=
  ∃ S : Rule, Pos S ∧ size S k M ∧ SG S (code p)

theorem full_budget {p : Bits} (hp : p 0=true) (k M : Nat) :
    FullDst p k M ↔ 9≤k ∧ 80≤M ∧ FullSrc p (k-9) ((M+50)/91) := by
  constructor
  · rintro ⟨S,pos,b,h⟩
    obtain ⟨hk,hm,br⟩ := reverse_size hp (N:=91) (by decide) h (fun _ _ => rfl) b
    obtain ⟨out,one,_⟩ := canonical hp pos h
    exact ⟨hk,hm,pull S,fun _ z => z.1,one,br,out⟩
  · rintro ⟨hk,hm,T,pos,one,b,h⟩
    exact ⟨lift T,Ports.valid certificate pos,forward_size hk hm b,
      Ports.certify certificate pos one h⟩

theorem to_rules {T : Rule} {p : Bits} {L : List Nat}
    (h : Out T p) (e : ∀ s, T s ↔ s ∈ L) : Counter.Rules L p := by
  intro i
  rw [h]
  apply not_congr
  constructor
  · rintro ⟨t,j,ht,r,v⟩
    exact ⟨j,t,(e t).mp ht,by omega,v⟩
  · rintro ⟨j,t,ht,r,v⟩
    exact ⟨t,j,(e t).mpr ht,by omega,v⟩

theorem from_rules {p : Bits} {L : List Nat} (h : Counter.Rules L p) :
    Out (fun s => s ∈ L) p := by
  intro i
  rw [h]
  apply not_congr
  constructor
  · rintro ⟨j,t,ht,r,v⟩
    exact ⟨t,j,ht,by omega,v⟩
  · rintro ⟨t,j,ht,r,v⟩
    exact ⟨j,t,ht,by omega,v⟩

def ExactPrefix (L : List Nat) (H b m : Nat) : Prop :=
  ∀ (D : List Nat) (f : Bits) (M : Nat), Counter.Rules D f →
    (∀ i, i<H → f i=Counter.loss L i) → (∀ s ∈ D, s≤M) →
    b≤D.length ∧ m≤M

theorem old_bound : ExactPrefix (Counter.moves 2) 2100 34 264 := by
  intro D f M rules eq bd
  obtain ⟨s,hs,m⟩ := Counter.Inverse.necessary rules eq 445 (by decide +kernel)
  have x : ∀ t ∈ Counter.Inverse.options 445, 264 ≤ t := by decide +kernel
  exact ⟨Counter.Inverse.lower rules eq,Nat.le_trans (x s m) (bd _ hs)⟩

theorem new_bound : ExactPrefix (Twin.moves 2) 1140 30 231 := by
  intro D f M rules eq bd
  exact ⟨Twin.Inverse.lower rules eq,Twin.Inverse.max_lower rules eq bd⟩

theorem cost_transfer {L : List Nat} {H b m N : Nat}
    (hb : L.length=b) (h1 : 1 ∈ L) (hm : 2≤m)
    (bounds : ∀ s ∈ L, 0<s ∧ s≤m)
    (lo : ExactPrefix L H b m) (hn : 91≤N) (cov : 91*H≤N+54) (k M : Nat) :
    (Dst (Counter.loss L) N k M ↔ b+9≤k ∧ 91*m-50≤M) ∧
    (FullDst (Counter.loss L) k M ↔ b+9≤k ∧ 91*m-50≤M) := by
  have pos : ∀ s ∈ L, 0<s := fun s h => (bounds s h).1
  have hf := Counter.plays pos
  have hp : Counter.loss L 0=true := by
    apply (hf 0).mpr
    rintro ⟨j,t,ht,e,_⟩
    have := pos t ht
    omega
  have direct : FullDst (Counter.loss L) k M → Dst (Counter.loss L) N k M := by
    rintro ⟨S,h,bd,eq⟩
    exact ⟨S,h,bd,_,eq,fun _ _ => rfl⟩
  have low : Dst (Counter.loss L) N k M → b+9≤k ∧ 91*m-50≤M := by
    intro h
    obtain ⟨_,_,T,ht,_,⟨⟨D,len,e⟩,bd⟩,eq⟩ := (budget hp hn k M).mp h
    obtain ⟨_,_⟩ := lo D (solve T) ((M+50)/91) (to_rules (solved ht) e)
      (fun i hi => eq i (by omega)) (fun t tD => bd t ((e t).mpr tD))
    omega
  have up : b+9≤k ∧ 91*m-50≤M → FullDst (Counter.loss L) k M := by
    intro h
    apply (full_budget hp k M).mpr
    refine ⟨by omega,by omega,fun s => s ∈ L,pos,h1,⟨⟨L,by omega,fun _ => Iff.rfl⟩,?_⟩,from_rules hf⟩
    intro s hs
    have := (bounds s hs).2
    omega
  exact ⟨⟨low,direct ∘ up⟩,⟨low ∘ direct,up⟩⟩

theorem old_exact {N : Nat} (hn : 191046≤N) (k M : Nat) :
    (Dst (Counter.loss (Counter.moves 2)) N k M ↔ 43≤k ∧ 23974≤M) ∧
    (FullDst (Counter.loss (Counter.moves 2)) k M ↔ 43≤k ∧ 23974≤M) := by
  obtain ⟨_,len,_,bd⟩ := Counter.move_spec (n:=2) (by decide)
  exact cost_transfer len (by decide) (by decide) bd old_bound (by omega) (by omega) k M

theorem new_exact {N : Nat} (hn : 103686≤N) (k M : Nat) :
    (Dst (Counter.loss (Twin.moves 2)) N k M ↔ 39≤k ∧ 20971≤M) ∧
    (FullDst (Counter.loss (Twin.moves 2)) k M ↔ 39≤k ∧ 20971≤M) := by
  obtain ⟨_,len,_,bd⟩ := Twin.move_spec (n:=2) (by decide)
  exact cost_transfer len (by decide) (by decide) bd new_bound (by omega) (by omega) k M

end FewCost
