import Ports
import Four

namespace Height13.Sharp
open R16
set_option maxRecDepth 200000
set_option maxHeartbeats 100000000

def fixed : List Nat := [2,5,6,8,11,45,46,72,111,201,267,279,345,396,462,474,540]
def offsets : List Nat := [189,123]
def lift (T : Rule) := Ports.moves 273 fixed offsets T

def block (x : Bool) (n : Nat) : Nat :=
  match n%13 with
  | 0 | 1 | 4 => 0
  | 2 | 3 | 6 => 1
  | 8 | 9 => 2
  | 5 => match n/13 with
    | 0 | 12 => if x then 2 else 4
    | 1 | 13 => if x then 4 else 5
    | 4 | 10 | 16 | 19 => 5
    | 6 => if x then 4 else 2
    | 7 => if x then 5 else 4
    | _ => 4
  | 12 => match n/13 with
    | 0 | 1 | 4 | 6 | 7 | 10 | 12 | 13 | 16 | 18 | 19 => 2
    | 2 | 14 => if x then 2 else 5
    | 3 | 15 => if x then 4 else 2
    | 8 => if x then 5 else 2
    | 9 => if x then 2 else 4
    | _ => 5
  | _ => 3

def code (p : Bits) := encode 273 block p

theorem certificate : Ports.Test 273 5 fixed offsets block where
  width := by decide
  offset := by decide +kernel
  small := by decide +kernel
  bound := by decide +kernel
  fixed := by decide +kernel
  shifted := by decide +kernel
  lower := by decide +kernel

theorem decode (p : Bits) (i : Nat) :
    code p (273*i+5)=2 ↔ p i=true := by
  unfold code
  rw [enc_cell (by decide) _ _ (by decide)]
  cases p i <;> decide +kernel

theorem zero (p : Bits) (n : Nat) : code p n=0 ↔ Four.profile n := by
  have z : ∀ x : Bool, ∀ r : Fin 273, block x r.val=0 ↔ Four.profile r.val := by decide +kernel
  have h : code p n=0 ↔ Four.profile (n%273) := z (p (n/273)) ⟨n%273,by omega⟩
  unfold Four.profile at *
  rwa [show n%273%13=n%13 by omega] at h


/-- The three admissible marker positions do not contain a complete
    nontrivial translation orbit. This works even on a constant tail. -/
def mark (r : Nat) := r=5 ∨ r=83 ∨ r=161
instance (r : Nat) : Decidable (mark r) := by unfold mark;infer_instance

theorem marker (p : Bits) (n : Nat) (r : n%13=5) (v : code p n=2) :
    mark (n%273) := by
  have z : ∀ x : Bool, ∀ j : Fin 273, j.val%13=5 → block x j.val=2 → mark j.val :=
    by decide +kernel
  exact z (p (n/273)) ⟨n%273,by omega⟩ (by change n%273%13=5;omega) v

theorem align (p : Bits) {d N} (h : Rep (code p) d N) (div : 13 ∣ d) : 273 ∣ d := by
  have init : ∃ n, N≤n ∧ n%13=5 ∧ code p n=2 := by
    cases e : p N with
    | true => exact ⟨273*N+5,by omega,by omega,(decode _ _).mpr e⟩
    | false =>
      refine ⟨273*N+83,by omega,by omega,?_⟩
      unfold code
      rw [enc_cell (by decide) _ _ (by decide),e]
      decide +kernel
  obtain ⟨n,hn,r,v⟩ := init
  have t (i) (le : N≤i) (c : i%13=5) (e : code p i=2) :
      (i+d)%13=5 ∧ code p (i+d)=2 :=
    ⟨by omega,(h.2 _ le).trans e⟩
  obtain ⟨r1,v1⟩ := t n hn r v
  obtain ⟨r2,v2⟩ := t _ (by omega) r1 v1
  obtain ⟨r3,v3⟩ := t _ (by omega) r2 v2
  have a := marker p _ r v
  have b := marker p _ r1 v1
  have c := marker p _ r2 v2
  have e := marker p _ r3 v3
  unfold mark at a b c e
  exact Nat.dvd_of_mod_eq_zero (by omega)

theorem period (p : Bits) (d N : Nat) :
    Rep (code p) d N ↔ ∃ q, d=273*q ∧ Rep p q ((N+65)/273) := by
  have align := @Ports.shifted_cut 273 block 207 65 rfl (by decide +kernel)
    (by decide +kernel) p
  constructor
  · intro h
    have dd : 13 ∣ d := by
      apply Four.profile_dvd
      refine ⟨h.1,N,fun i hi => propext ?_⟩
      rw [← zero p,← zero p,h.2 _ hi]
    have f : 273 ∣ d := Sharp.align p h dd
    obtain ⟨q,rfl⟩ := f
    exact ⟨q,rfl,(align q N).mp h⟩
  · rintro ⟨q,rfl,h⟩
    exact (align q N).mpr h

theorem general {T : Rule} {p : Bits} (ht : Pos T) (one : T 1) (hp : Out T p) :
    PureGame.Positive (lift T) ∧ PureGame.IsSG (lift T) (code p) ∧
    (∀ g, PureGame.IsSG (lift T) g → g=code p) ∧
    (fun n => code p n=0) = Four.profile ∧ (∀ n, code p n ≤ 5) ∧ code p 57=5 ∧
    (∀ i, code p (273*i+5)=2 ↔ p i=true) ∧
    (∀ d N, Rep (code p) d N ↔ ∃ q, d=273*q ∧ Rep p q ((N+65)/273)) := by
  have x : PureGame.Positive (lift T) := Ports.valid certificate ht
  have y := Ports.bridge certificate ht one hp
  have ini : p 0=true := by
    apply (hp 0).mpr
    rintro ⟨t,j,u,h,_⟩
    have := ht t u
    omega
  refine ⟨x,y,fun _ z => PureGame.unique x z y,funext (fun n => propext (zero p n)),
    Ports.value_bound certificate p,?_,decode p,period p⟩
  change block (p 0) 57=5
  rw [ini]
  decide +kernel

end Height13.Sharp
