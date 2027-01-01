import Ports
import Block

namespace Height13.Solo
open G13
set_option maxRecDepth 100000
set_option maxHeartbeats 32000000

def fixed : List Nat := [2, 3, 5, 8, 10, 24, 28, 35, 48, 108, 119, 243]
def offsets : List Nat := [100]
def lift (T : Rule) := Ports.moves 143 fixed offsets T

def block (x : Bool) (n : Nat) : Nat :=
  match n%13 with
  | 0 | 1 | 7 => 0
  | 2 | 3 | 9 => 1
  | 4 | 5 | 11 => 2
  | 6 => match n/13 with
    | 0 => 3
    | 1 => 3
    | 2 => 3
    | 3 => 5
    | 4 => 5
    | 5 => 4
    | 6 => if x then 4 else 3
    | 7 => 4
    | 8 => 6
    | 9 => 5
    | _ => if x then 3 else 6
  | 8 => match n/13 with
    | 0 => 4
    | 1 => 4
    | 2 => 4
    | 3 => 6
    | 4 => 6
    | 5 => 3
    | 6 => if x then 3 else 4
    | 7 => 3
    | 8 => 5
    | 9 => 6
    | _ => if x then 4 else 5
  | 10 => match n/13 with
    | 0 => 3
    | 1 => 3
    | 2 => if x then 3 else 5
    | 3 => 5
    | 4 => 5
    | 5 => 4
    | 6 => if x then 4 else 3
    | 7 => 4
    | 8 => 6
    | 9 => 5
    | _ => 6
  | _ => match n/13 with
    | 0 => 4
    | 1 => 4
    | 2 => if x then 4 else 6
    | 3 => 6
    | 4 => 6
    | 5 => 3
    | 6 => if x then 3 else 4
    | 7 => 3
    | 8 => 5
    | 9 => 6
    | _ => 5

def code (p : Bits) := encode 143 block p

theorem certificate : Ports.Test 143 6 fixed offsets block where
  width := by decide
  offset := by decide +kernel
  small := by decide +kernel
  bound := by decide +kernel
  fixed := by decide +kernel
  shifted := by decide +kernel
  lower := by decide +kernel

theorem decode (p : Bits) (i : Nat) :
    code p (143*i+36)=3 ↔ p i=true := by
  unfold code
  rw [enc_cell (by decide) _ _ (by decide)]
  cases p i <;> decide +kernel

theorem zero (p : Bits) (n : Nat) : code p n=0 ↔ PureExp.profile n := by
  have z : ∀ x : Bool, ∀ r : Fin 143, block x r.val=0 ↔ PureExp.profile r.val := by decide +kernel
  have h : code p n=0 ↔ PureExp.profile (n%143) := z (p (n/143)) ⟨n%143,by omega⟩
  unfold PureExp.profile at *
  rwa [show n%143%13=n%13 by omega] at h

theorem period (p : Bits) (d N : Nat) :
    Rep (code p) d N ↔ ∃ q, d=143*q ∧ Rep p q ((N+4)/143) := by
  have align := @Ports.shifted_cut 143 block 138 4 rfl (by decide +kernel)
    (by decide +kernel) p
  constructor
  · intro h
    have dd : 13 ∣ d := by
      apply PureExp.profile_dvd
      refine ⟨h.1,N,fun i hi => propext ?_⟩
      rw [← zero p,← zero p,h.2 _ hi]
    have f : 143 ∣ d := Ports.sync (w:=block) (a:=10) (c:=10) (b:=32) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide +kernel) p h dd
    obtain ⟨q,rfl⟩ := f
    exact ⟨q,rfl,(align q N).mp h⟩
  · rintro ⟨q,rfl,h⟩
    exact (align q N).mpr h

theorem general {T : Rule} {p : Bits} (ht : Pos T) (one : T 1) (hp : Out T p) :
    PureGame.Positive (lift T) ∧ PureGame.IsSG (lift T) (code p) ∧
    (∀ g, PureGame.IsSG (lift T) g → g=code p) ∧
    (fun n => code p n=0) = PureExp.profile ∧ (∀ n, code p n ≤ 6) ∧ code p 47=6 ∧
    (∀ i, code p (143*i+36)=3 ↔ p i=true) ∧
    (∀ d N, Rep (code p) d N ↔ ∃ q, d=143*q ∧ Rep p q ((N+4)/143)) := by
  have x : PureGame.Positive (lift T) := Ports.valid certificate ht
  have y := Ports.bridge certificate ht one hp
  have ini : p 0=true := by
    apply (hp 0).mpr
    rintro ⟨t,j,u,h,_⟩
    have := ht t u
    omega
  refine ⟨x,y,fun _ z => PureGame.unique x z y,funext (fun n => propext (zero p n)),
    Ports.value_bound certificate p,?_,decode p,period p⟩
  change block (p 0) 47=6
  rw [ini]
  decide +kernel

end Height13.Solo
