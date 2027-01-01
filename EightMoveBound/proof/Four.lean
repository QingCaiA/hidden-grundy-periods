import Ports
import Block

namespace Height13.Four
open G13
set_option maxRecDepth 100000
set_option maxHeartbeats 32000000

def profile (n : Nat) := n%13=0 ∨ n%13=1 ∨ n%13=4
instance (n : Nat) : Decidable (profile n) := by unfold profile;infer_instance

theorem pure_profile : PureGame.Pure profile 13 := by
  refine ⟨by decide,fun n => propext ?_⟩
  unfold profile
  omega

theorem profile_dvd {d : Nat} (h : PureGame.Tail profile d) : 13 ∣ d := by
  obtain ⟨_,N,e⟩ := h
  have h0 := (e (13*N) (by omega)).mpr (by unfold profile;omega)
  have h1 := (e (13*N+1) (by omega)).mpr (by unfold profile;omega)
  unfold profile at h0 h1
  exact Nat.dvd_of_mod_eq_zero (by omega)

theorem profile_least : PureGame.Least profile 13 :=
  ⟨⟨by decide,0,fun n _ => pure_profile.2 n⟩,fun _ h => Nat.le_of_dvd h.1 (profile_dvd h)⟩

def fixed : List Nat := [2,5,6,8,11,20,32,46,72,123,136,163,176]
def offsets : List Nat := [59,19]
def lift (T : Rule) := Ports.moves 104 fixed offsets T

def block (x : Bool) (n : Nat) : Nat :=
  match n%13 with
  | 0 | 1 | 4 => 0
  | 2 | 3 | 6 => 1
  | 8 | 9 => 2
  | 5 => match n/13 with
    | 0 => if x then 2 else 5
    | 1 => if x then 4 else 2
    | 2 => if x then 2 else 4
    | 3 => if x then 4 else 5
    | _ => 5
  | 12 => match n/13 with
    | 0 => if x then 2 else 6
    | 1 | 3 => if x then 4 else 2
    | 2 | 4 => if x then 2 else 4
    | 5 => if x then 4 else 6
    | _ => 6
  | _ => 3

def code (p : Bits) := encode 104 block p

theorem certificate : Ports.Test 104 6 fixed offsets block where
  width := by decide
  offset := by decide +kernel
  small := by decide +kernel
  bound := by decide +kernel
  fixed := by decide +kernel
  shifted := by decide +kernel
  lower := by decide +kernel

theorem decode (p : Bits) (i : Nat) :
    code p (104*i+5)=2 ↔ p i=true := by
  unfold code
  rw [enc_cell (by decide) _ _ (by decide)]
  cases p i <;> decide +kernel

theorem zero (p : Bits) (n : Nat) : code p n=0 ↔ profile n := by
  have z : ∀ x : Bool, ∀ r : Fin 104, block x r.val=0 ↔ profile r.val := by decide +kernel
  have h : code p n=0 ↔ profile (n%104) := z (p (n/104)) ⟨n%104,by omega⟩
  unfold profile at *
  rwa [show n%104%13=n%13 by omega] at h

theorem period (p : Bits) (d N : Nat) :
    Rep (code p) d N ↔ ∃ q, d=104*q ∧ Rep p q ((N+26)/104) := by
  have align := @Ports.shifted_cut 104 block 77 26 rfl (by decide +kernel)
    (by decide +kernel) p
  constructor
  · intro h
    have dd : 13 ∣ d := by
      apply profile_dvd
      refine ⟨h.1,N,fun i hi => propext ?_⟩
      rw [← zero p,← zero p,h.2 _ hi]
    have f : 104 ∣ d := Ports.sync (w:=block) (a:=5) (c:=77) (b:=12) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide +kernel) p h dd
    obtain ⟨q,rfl⟩ := f
    exact ⟨q,rfl,(align q N).mp h⟩
  · rintro ⟨q,rfl,h⟩
    exact (align q N).mpr h

theorem general {T : Rule} {p : Bits} (ht : Pos T) (one : T 1) (hp : Out T p) :
    PureGame.Positive (lift T) ∧ PureGame.IsSG (lift T) (code p) ∧
    (∀ g, PureGame.IsSG (lift T) g → g=code p) ∧
    (fun n => code p n=0) = profile ∧ (∀ n, code p n ≤ 6) ∧ code p 90=6 ∧
    (∀ i, code p (104*i+5)=2 ↔ p i=true) ∧
    (∀ d N, Rep (code p) d N ↔ ∃ q, d=104*q ∧ Rep p q ((N+26)/104)) := by
  have x : PureGame.Positive (lift T) := Ports.valid certificate ht
  have y := Ports.bridge certificate ht one hp
  have ini : p 0=true := by
    apply (hp 0).mpr
    rintro ⟨t,j,u,h,_⟩
    have := ht t u
    omega
  refine ⟨x,y,fun _ z => PureGame.unique x z y,funext (fun n => propext (zero p n)),
    Ports.value_bound certificate p,?_,decode p,period p⟩
  change block (p 0) 90=6
  rw [ini]
  decide +kernel

end Height13.Four
