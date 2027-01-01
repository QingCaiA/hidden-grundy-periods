import Template
import PureGame.Basic

/- Keep the zero pattern 13-periodic while letting the information block use
   nine copies of that skeleton. True is a loss in the source game. -/
namespace PureExp
open G13
set_option maxRecDepth 100000
set_option maxHeartbeats 32000000

def fixed : List Nat := [2,3,5,8,11,22,30,37,43,54,63,74,80,87,106]
def move (t : Nat) := 117*t-24
def lift (T : Rule) := moves 117 24 fixed T
def profile (n : Nat) := n%13=0 ∨ n%13=1 ∨ n%13=7
instance (n : Nat) : Decidable (profile n) := by unfold profile;infer_instance

def block (x : Bool) (n : Nat) : Nat :=
  let i := n/13
  match n%13 with
  | 0 | 1 | 7 => 0
  | 2 | 3 | 9 => 1
  | 4 | 5 | 11 => 2
  | 6 => if i=8 then 9 else if i%4<2 then 3 else 5
  | 8 => if i<2 then 4 else if i<4 then 6 else if i<6 then 4 else
      if i<8 then 7 else if x then 10 else 7
  | 10 => if i<2 then 3 else if i<4 then 5 else if i<6 then 6 else
      if i<8 then 8 else if x then 7 else 8
  | _ => if i<2 then 4 else if i<4 then 3 else if i=4 then 5 else
      if i=5 then 4 else if i=6 then (if x then 7 else 9) else if i=7 then 6 else
      if x then 8 else 9

def code (p : Bits) := encode 117 block p

theorem certificate : Test 117 24 10 fixed block where
  width := by decide
  offset := by decide
  small := by decide +kernel
  bound := by decide +kernel
  fixed := by decide +kernel
  shifted := by decide +kernel
  lower := by decide +kernel

theorem at_cell (p : Bits) (i r : Nat) (hr : r<117) :
    code p (117*i+r) = block (p i) r := enc_cell (by decide) i r hr

theorem decode (p : Bits) (i : Nat) :
    (code p (117*i+90)=7 ↔ p i=true) ∧
    (code p (117*i+116)=8 ↔ p i=true) := by
  rw [at_cell _ _ _ (by decide),at_cell _ _ _ (by decide)]
  cases p i <;> decide +kernel

theorem zero (p : Bits) (n : Nat) : code p n=0 ↔ profile n := by
  have z : ∀ x : Bool, ∀ r : Fin 117, block x r.val=0 ↔ profile r.val := by decide +kernel
  have h : code p n=0 ↔ profile (n%117) := z (p (n/117)) ⟨n%117,by omega⟩
  unfold profile at *
  rwa [show n%117%13=n%13 by omega] at h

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

theorem marker (p : Bits) (n : Nat) :
    (n%13=6 ∧ code p n=9) ↔ n%117=110 := by
  have z : ∀ x : Bool, ∀ r : Fin 117, (r.val%13=6 ∧ block x r.val=9) ↔ r.val=110 := by
    decide +kernel
  have e := z (p (n/117)) ⟨n%117,by omega⟩
  change (n%117%13=6 ∧ code p n=9) ↔ n%117=110 at e
  rwa [show n%117%13=n%13 by omega] at e

theorem period (p : Bits) (d N : Nat) :
    Rep (code p) d N ↔ ∃ q, d=117*q ∧ Rep p q (N/117) := by
  have moveRows := @aligned 117 block (by decide) (by decide +kernel) p
  constructor
  · rintro ⟨hd,e⟩
    have dd : 13 ∣ d := by
      apply profile_dvd
      refine ⟨hd,N,fun i hi => propext ?_⟩
      rw [← zero p,← zero p,e _ hi]
    have t := (marker p (117*N+110)).mpr (by omega)
    have l : (117*N+110+d)%117=110 :=
      (marker p _).mp ⟨by omega,(e _ (by omega)).trans t.2⟩
    have f : 117 ∣ d := Nat.dvd_of_mod_eq_zero (by omega)
    obtain ⟨q,rfl⟩ := f
    exact ⟨q,rfl,(moveRows q N).mp ⟨hd,e⟩⟩
  · rintro ⟨q,rfl,h⟩
    exact (moveRows q N).mpr h

theorem bridge {T : Rule} {p : Bits} (ht : Pos T) (hp : Out T p) :
    PureGame.IsSG (lift T) (code p) := by
  have sg := certify certificate ht hp
  intro n
  constructor
  · intro s h le val
    exact (sg n).1 ⟨s,n-s,h,by omega,val⟩
  · intro v hv
    obtain ⟨s,j,h,idx,eq⟩ := (sg n).2 v hv
    exact ⟨s,h,by omega,by rwa [show n-s=j by omega]⟩

theorem general {T : Rule} {p : Bits} (ht : Pos T) (hp : Out T p) :
    PureGame.Positive (lift T) ∧ PureGame.IsSG (lift T) (code p) ∧
    (∀ g, PureGame.IsSG (lift T) g → g=code p) ∧
    (fun n => code p n=0) = profile ∧ (∀ n, code p n ≤ 10) ∧ code p 112=10 ∧
    (∀ i, code p (117*i+90)=7 ↔ p i=true) ∧
    (∀ d N, Rep (code p) d N ↔ ∃ q, d=117*q ∧ Rep p q (N/117)) := by
  have x : PureGame.Positive (lift T) := valid certificate ht
  have y := bridge ht hp
  have ini : p 0=true := by
    apply (hp 0).mpr
    rintro ⟨t,j,u,h,_⟩
    have := ht t u
    omega
  refine ⟨x,y,fun _ z => PureGame.unique x z y,funext (fun n => propext (zero p n)),
     value_bound certificate p,?_,fun i => (decode p i).1,period p⟩
  change block (p 0) 112=10
  rw [ini]
  decide +kernel
end PureExp
