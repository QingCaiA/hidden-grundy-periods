import Ports
import Block

namespace Height13.Low
open R16
set_option maxRecDepth 100000
set_option maxHeartbeats 32000000

def fixed : List Nat := [2, 3, 5, 8, 10, 15, 22, 35, 95]
def offsets : List Nat := [28, 9]
def lift (T : Rule) := Ports.moves 117 fixed offsets T

def block (x : Bool) (n : Nat) : Nat :=
  match n%13 with
  | 0 | 1 | 7 => 0
  | 2 | 3 | 9 => 1
  | 4 | 5 | 11 => 2
  | 6 => match n/13 with
    | 0 => 3
    | 1 => if x then 3 else 4
    | 2 => 4
    | 3 => 4
    | 4 => if x then 4 else 5
    | 5 => if x then 5 else 3
    | 6 => 3
    | 7 => 3
    | _ => 3
  | 8 => match n/13 with
    | 0 => 4
    | 1 => if x then 4 else 5
    | 2 => 5
    | 3 => if x then 3 else 5
    | 4 => 3
    | 5 => if x then 3 else 6
    | 6 => if x then 4 else 6
    | 7 => 4
    | _ => 4
  | 10 => match n/13 with
    | 0 => if x then 3 else 5
    | 1 => 3
    | 2 => if x then 3 else 6
    | 3 => if x then 4 else 6
    | 4 => 4
    | 5 => 4
    | 6 => if x then 5 else 4
    | 7 => 5
    | _ => 5
  | _ => match n/13 with
    | 0 => if x then 4 else 3
    | 1 => 4
    | 2 => 4
    | 3 => if x then 5 else 4
    | 4 => if x then 3 else 5
    | 5 => 3
    | 6 => 3
    | 7 => 3
    | _ => 3

def code (p : Bits) := encode 117 block p

theorem certificate : Ports.Test 117 6 fixed offsets block where
  width := by decide
  offset := by decide +kernel
  small := by decide +kernel
  bound := by decide +kernel
  fixed := by decide +kernel
  shifted := by decide +kernel
  lower := by decide +kernel

theorem decode (p : Bits) (i : Nat) :
    code p (117*i+10)=3 ↔ p i=true := by
  unfold code
  rw [enc_cell (by decide) _ _ (by decide)]
  cases p i <;> decide +kernel

theorem zero (p : Bits) (n : Nat) : code p n=0 ↔ PureExp.profile n := by
  have z : ∀ x : Bool, ∀ r : Fin 117, block x r.val=0 ↔ PureExp.profile r.val := by decide +kernel
  have h : code p n=0 ↔ PureExp.profile (n%117) := z (p (n/117)) ⟨n%117,by omega⟩
  unfold PureExp.profile at *
  rwa [show n%117%13=n%13 by omega] at h

theorem period (p : Bits) (d N : Nat) :
    Rep (code p) d N ↔ ∃ q, d=117*q ∧ Rep p q ((N+28)/117) := by
  have align := @Ports.shifted_cut 117 block 88 28 rfl (by decide +kernel)
    (by decide +kernel) p
  constructor
  · intro h
    have dd : 13 ∣ d := by
      apply PureExp.profile_dvd
      refine ⟨h.1,N,fun i hi => propext ?_⟩
      rw [← zero p,← zero p,h.2 _ hi]
    have f : 117 ∣ d := Ports.sync (w:=block) (a:=10) (c:=10) (b:=19) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide +kernel) p h dd
    obtain ⟨q,rfl⟩ := f
    exact ⟨q,rfl,(align q N).mp h⟩
  · rintro ⟨q,rfl,h⟩
    exact (align q N).mpr h

theorem general {T : Rule} {p : Bits} (ht : Pos T) (one : T 1) (hp : Out T p) :
    PureGame.Positive (lift T) ∧ PureGame.IsSG (lift T) (code p) ∧
    (∀ g, PureGame.IsSG (lift T) g → g=code p) ∧
    (fun n => code p n=0) = PureExp.profile ∧ (∀ n, code p n ≤ 6) ∧ code p 153=6 ∧
    (∀ i, code p (117*i+10)=3 ↔ p i=true) ∧
    (∀ d N, Rep (code p) d N ↔ ∃ q, d=117*q ∧ Rep p q ((N+28)/117)) := by
  have x : PureGame.Positive (lift T) := Ports.valid certificate ht
  have y := Ports.bridge certificate ht one hp
  have ini : p 0=true := by
    apply (hp 0).mpr
    rintro ⟨t,j,u,h,_⟩
    have := ht t u
    omega
  have n1 : p 1=false := by
    cases e : p 1 with
    | false => rfl
    | true => exact ((hp _).mp e ⟨1,0,one,rfl,ini⟩).elim
  refine ⟨x,y,fun _ z => PureGame.unique x z y,funext (fun n => propext (zero p n)),
    Ports.value_bound certificate p,?_,decode p,period p⟩
  change block (p 1) 36=6
  rw [n1]
  decide +kernel

end Height13.Low
