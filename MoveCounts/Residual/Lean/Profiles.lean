import Palette
import PureGame.Five
namespace Delay
open PureGame PureGame.Rigidity

def F4 := [11,8,6,5,2]
def R4 := [2,5,6,7,8,11]
def F7 := [8,5,3,2]
def R7 := [2,3,4,5,8,9,10,11]

noncomputable def P4 (r : Nat) : List Nat :=
  if r=5 ∨ r=12 then [2,4] else [get block4 r]
noncomputable def P7 (r : Nat) : List Nat :=
  if r=6 ∨ r=8 ∨ r=10 ∨ r=12 then [3,4] else [get block7 r]

set_option maxHeartbeats 2000000

theorem test4 : Test 13 4 F4 R4 block4 P4 := by decide +kernel
theorem test7 : ∀ A ∈ choices7, Test 13 4 A R7 block7 P7 := by decide +kernel

def Base (S : Nat → Prop) (F R : List Nat) :=
  (∀ s ∈ F, S s) ∧ (∀ s, S s → s%13 ∈ R)

theorem base4 {S} (a : Prefix S choice4) (b : Avoids S [0,1,3,4,9,10,12]) :
    Base S F4 R4 := by
  constructor
  · intro s sm
    have t : s < 13 := by simp [F4] at sm; omega
    exact (a s t).mpr sm
  · intro s ss
    have h := b s ss
    simp [R4] at h ⊢
    omega

theorem base7 {S A} (a : A ∈ choices7) (b : Prefix S A) (c : Avoids S [0,1,6,7,12]) :
    Base S A R7 := by
  constructor
  · intro s sm
    have h : ∀ T ∈ choices7, ∀ x ∈ T, x < 13 := by decide +kernel
    exact (b s (h A a s sm)).mpr sm
  · intro s ss
    have h := c s ss
    simp [R7] at h ⊢
    omega

/-- No extra moves of residue 7. This permits an arbitrary set of
    extra moves, including infinitely many in the other five classes. -/
theorem unchanged4 {S g} (hs : Positive S) (hg : IsSG S g)
    (b : Base S F4 R4) (none : ∀ s, S s → s%13 ≠ 7) : g = fiveValue := by
  apply unique hs hg
  have aux : ∀ r ∈ R4, r ≠ 7 → ∀ i : Fin 13,
      fiveValue i.val ≠ fiveValue (13+(i.val+r)%13) ∧
      fiveValue (13+i.val) ≠ fiveValue (13+(i.val+r)%13) := by decide +kernel
  intro n
  constructor
  · intro s ss sn
    have e := aux _ (b.2 s ss) (none s ss) ⟨(n-s)%13,by omega⟩
    have h : ((n-s)%13+s%13)%13=n%13 := by rw [← Nat.add_mod,Nat.sub_add_cancel sn]
    change (fiveValue ((n-s)%13) ≠ fiveValue (13+(((n-s)%13+s%13)%13))) ∧
      (fiveValue (13+(n-s)%13) ≠ fiveValue (13+(((n-s)%13+s%13)%13))) at e
    rw [h] at e
    by_cases small : n<13
    · have short : s ∈ F4 := by
        have := b.2 _ ss
        have := none s ss
        simp [F4,R4,Nat.mod_eq_of_lt (show s < 13 by omega)] at *
        omega
      exact (five_isSG (S:=fun t => t ∈ F4) (fun _ => Iff.rfl) _).1 _ short sn
    have later (m : Nat) (w : 13≤m) : fiveValue m = fiveValue (13+m%13) := by
      simp [fiveValue,show m ≠ 5 by omega,show 13+m%13 ≠ 5 by omega]
    rw [later n (by omega)]
    by_cases t : n-s<13
    · rw [Nat.mod_eq_of_lt t] at e
      exact e.1
    rw [later (n-s) (by omega)]
    exact e.2
  · intro v hv
    obtain ⟨s,sm,sn,e⟩ := (five_isSG (S:=fun t => t ∈ F4) (fun _ => Iff.rfl) n).2 _ hv
    exact ⟨s,b.1 s sm,sn,e⟩

theorem pal4 {S g} (hs : Positive S) (hg : IsSG S g) (b : Base S F4 R4)
    (hw : Word block4 g 13) (cap : ∀ n, g n ≤ 4) (i r : Nat) (hr : r<13) :
    g (13*i+r) ∈ P4 r := by
  have e := palette (by decide) hs hg hw b.1 b.2 test4 (13*i+r)
  rwa [Nat.min_eq_left (cap _), Nat.mul_add_mod, Nat.mod_eq_of_lt hr] at e

theorem pal7 {S g A} (ha : A ∈ choices7) (hs : Positive S) (hg : IsSG S g) (b : Base S A R7)
    (hw : Word block7 g 13) (cap : ∀ n, g n ≤ 4) (i r : Nat) (hr : r<13) :
    g (13*i+r) ∈ P7 r := by
  have e := palette (by decide) hs hg hw b.1 b.2 (test7 A ha) (13*i+r)
  rwa [Nat.min_eq_left (cap _), Nat.mul_add_mod, Nat.mod_eq_of_lt hr] at e

end Delay
