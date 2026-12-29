import Block
namespace PureExp.Compact
open R16
set_option maxRecDepth 100000
set_option maxHeartbeats 32000000

def fixed : List Nat := [2,3,5,8,10,28,37,69,74,134,171]
def move (t : Nat) := 208*t-15
def lift (T : Rule) := moves 208 15 fixed T

def block (x : Bool) (n : Nat) : Nat :=
  let i := n/13
  match n%13 with
  | 0 | 1 | 7 => 0
  | 2 | 3 | 9 => 1
  | 4 | 5 | 11 => 2
  | 6 => if i<6 then 3 else if i<9 then 5 else if i<14 then 4 else 5
  | 8 => if i<6 then 4 else if i<8 then 6 else if i<13 then 3 else
      if i=13 && x then 5 else 6
  | 10 => if i<5 then 3 else if i<8 then 5 else if i<13 then 4 else
      if i=13 then (if x then 6 else 7) else if i=14 then (if x then 5 else 7) else
      if x then 7 else 5
  | _ => if i<5 then 4 else if i<7 then 6 else if i<13 then 3 else
      if i=13 then 5 else if i=14 then (if x then 6 else 5) else if x then 5 else 6

def code (p : Bits) := encode 208 block p

theorem certificate : Test 208 15 7 fixed block where
  width := by decide
  offset := by decide
  small := by decide +kernel
  bound := by decide +kernel
  fixed := by decide +kernel
  shifted := by decide +kernel
  lower := by decide +kernel

theorem at_cell (p : Bits) (i r : Nat) (hr : r<208) :
    code p (208*i+r) = block (p i) r := enc_cell (by decide) i r hr

theorem decode (p : Bits) (i : Nat) :
    (code p (208*i+177)=5 ↔ p i=true) ∧
    (code p (208*i+207)=5 ↔ p i=true) := by
  rw [at_cell _ _ _ (by decide),at_cell _ _ _ (by decide)]
  cases p i <;> decide +kernel

theorem zero (p : Bits) (n : Nat) : code p n=0 ↔ profile n := by
  have z : ∀ x : Bool, ∀ r : Fin 208, block x r.val=0 ↔ profile r.val := by decide +kernel
  have h : code p n=0 ↔ profile (n%208) := z (p (n/208)) ⟨n%208,by omega⟩
  unfold profile at *
  rwa [show n%208%13=n%13 by omega] at h

theorem marker (p : Bits) (n : Nat) :
    (n%13=6 ∧ code p n=4 ∧ code p (n+13)=5) ↔ n%208=175 := by
  have z : ∀ x : Bool, ∀ r : Fin 208, (r.val%13=6 ∧ block x r.val=4 ∧
      block x (r.val+13)=5) ↔ r.val=175 := by decide +kernel
  by_cases small : n%208<195
  · have e := z (p (n/208)) ⟨n%208,by omega⟩
    unfold code encode
    rw [show (n+13)/208=n/208 by omega,show (n+13)%208=n%208+13 by omega,
      ← show n%208%13=n%13 by omega]
    exact e
  · have never : ∀ x : Bool, ∀ r : Fin 208, 195 ≤ r.val → r.val%13=6 → block x r.val ≠ 4 :=
      by decide +kernel
    have v : n%13=6 → code p n ≠ 4 :=
      fun he => never _ ⟨n%208,by omega⟩ (by change 195≤n%208;omega)
        (by change n%208%13=6;omega)
    constructor
    · rintro ⟨m,y,_⟩
      exact (v m y).elim
    · intro e;omega

theorem period (p : Bits) (d N : Nat) :
    Rep (code p) d N ↔ ∃ q, d=208*q ∧ Rep p q (N/208) := by
  have moveRows := @aligned 208 block (by decide) (by decide +kernel) p
  constructor
  · rintro ⟨hd,e⟩
    have dd : 13 ∣ d := by
      apply profile_dvd
      refine ⟨hd,N,fun i hi => propext ?_⟩
      rw [← zero p,← zero p,e _ hi]
    have t := (marker p (208*N+175)).mpr (by omega)
    have l : (208*N+175+d)%208=175 :=
      (marker p _).mp ⟨by omega,(e _ (by omega)).trans t.2.1,by
        rw [show 208*N+175+d+13=208*N+175+13+d by omega, e _ (by omega)]
        exact t.2.2⟩
    have f : 208 ∣ d := Nat.dvd_of_mod_eq_zero (by omega)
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
    (fun n => code p n=0) = profile ∧ (∀ n, code p n ≤ 7) ∧ code p 205=7 ∧
    (∀ i, code p (208*i+177)=5 ↔ p i=true) ∧
    (∀ d N, Rep (code p) d N ↔ ∃ q, d=208*q ∧ Rep p q (N/208)) := by
  have x : PureGame.Positive (lift T) := valid certificate ht
  have y := bridge ht hp
  have ini : p 0=true := by
    apply (hp 0).mpr
    rintro ⟨t,j,u,h,_⟩
    have := ht t u
    omega
  refine ⟨x,y,fun _ z => PureGame.unique x z y,funext (fun n => propext (zero p n)),
     value_bound certificate p,?_,fun i => (decode p i).1,period p⟩
  change block (p 0) 205=7
  rw [ini]
  decide +kernel
end PureExp.Compact
