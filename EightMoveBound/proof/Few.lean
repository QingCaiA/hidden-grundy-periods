import Ports
import Block

namespace Height13.Few
open G13
set_option maxRecDepth 100000
set_option maxHeartbeats 32000000

def fixed : List Nat := [2, 3, 5, 8, 11, 17, 48, 74, 80]
def offsets : List Nat := [50]
def lift (T : Rule) := Ports.moves 91 fixed offsets T

def block (x : Bool) (n : Nat) : Nat :=
  match n%13 with
  | 0 | 1 | 7 => 0
  | 2 | 3 | 9 => 1
  | 4 | 5 | 11 => 2
  | 6 => match n/13 with
    | 0 => 3
    | 1 => 3
    | 2 => 3
    | 3 => 3
    | 4 => 5
    | 5 => 3
    | _ => if x then 6 else 5
  | 8 => match n/13 with
    | 0 => 4
    | 1 => 4
    | 2 => 4
    | 3 => 4
    | 4 => 6
    | 5 => 4
    | _ => if x then 5 else 7
  | 10 => match n/13 with
    | 0 => 3
    | 1 => 5
    | 2 => if x then 5 else 6
    | 3 => 5
    | 4 => 5
    | 5 => 6
    | _ => if x then 6 else 5
  | _ => match n/13 with
    | 0 => 4
    | 1 => 3
    | 2 => 3
    | 3 => 6
    | 4 => 3
    | 5 => 3
    | _ => if x then 7 else 6

def code (p : Bits) := encode 91 block p

theorem certificate : Ports.Test 91 7 fixed offsets block where
  width := by decide
  offset := by decide +kernel
  small := by decide +kernel
  bound := by decide +kernel
  fixed := by decide +kernel
  shifted := by decide +kernel
  lower := by decide +kernel

theorem decode (p : Bits) (i : Nat) :
    code p (91*i+36)=5 ↔ p i=true := by
  unfold code
  rw [enc_cell (by decide) _ _ (by decide)]
  cases p i <;> decide +kernel

theorem zero (p : Bits) (n : Nat) : code p n=0 ↔ PureExp.profile n := by
  have z : ∀ x : Bool, ∀ r : Fin 91, block x r.val=0 ↔ PureExp.profile r.val := by decide +kernel
  have h : code p n=0 ↔ PureExp.profile (n%91) := z (p (n/91)) ⟨n%91,by omega⟩
  unfold PureExp.profile at *
  rwa [show n%91%13=n%13 by omega] at h

theorem period (p : Bits) (d N : Nat) :
    Rep (code p) d N ↔ ∃ q, d=91*q ∧ Rep p q ((N+0)/91) := by
  have align := @Ports.shifted_cut 91 block 90 0 rfl (by decide +kernel)
    (by decide +kernel) p
  constructor
  · intro h
    have dd : 13 ∣ d := by
      apply PureExp.profile_dvd
      refine ⟨h.1,N,fun i hi => propext ?_⟩
      rw [← zero p,← zero p,h.2 _ hi]
    have f : 91 ∣ d := Ports.sync (w:=block) (a:=10) (c:=10) (b:=11) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide +kernel) p h dd
    obtain ⟨q,rfl⟩ := f
    exact ⟨q,rfl,(align q N).mp h⟩
  · rintro ⟨q,rfl,h⟩
    exact (align q N).mpr h

theorem general {T : Rule} {p : Bits} (ht : Pos T) (one : T 1) (hp : Out T p) :
    PureGame.Positive (lift T) ∧ PureGame.IsSG (lift T) (code p) ∧
    (∀ g, PureGame.IsSG (lift T) g → g=code p) ∧
    (fun n => code p n=0) = PureExp.profile ∧ (∀ n, code p n ≤ 7) ∧ code p 90=7 ∧
    (∀ i, code p (91*i+36)=5 ↔ p i=true) ∧
    (∀ d N, Rep (code p) d N ↔ ∃ q, d=91*q ∧ Rep p q ((N+0)/91)) := by
  have x : PureGame.Positive (lift T) := Ports.valid certificate ht
  have y := Ports.bridge certificate ht one hp
  have ini : p 0=true := by
    apply (hp 0).mpr
    rintro ⟨t,j,u,h,_⟩
    have := ht t u
    omega
  refine ⟨x,y,fun _ z => PureGame.unique x z y,funext (fun n => propext (zero p n)),
    Ports.value_bound certificate p,?_,decode p,period p⟩
  change block (p 0) 90=7
  rw [ini]
  decide +kernel

end Height13.Few
