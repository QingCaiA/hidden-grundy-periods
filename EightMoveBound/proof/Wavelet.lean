import Bits
namespace Cls
namespace Bands
open PureGame Delay Seven ZSix Dly
set_option maxHeartbeats 2400000
variable {S : Nat → Prop} {g : Nat → Nat} {a r b e s f h u d v j : Nat}

/-- Four intervals for the indicator of colour 3, not for the whole value. -/
def Mark (g : Nat → Nat) (a r s e d u j : Nat) :=
  (X g (s+j)=3 ↔ j<a+d) ∧
  (Y g (s+j)=3 ↔ r<j ∧ j<a+r+e) ∧
  (Z g (s+j)=3 ↔ d≤j ∧ j<r) ∧
  (W g (s+j)=3 ↔ j<u ∨ r+e≤j)

def Piece (g : Nat → Nat) (a r s e d : Nat) :=
  d+a≤r+1 ∧ ∃ u, ∀ j, j<a+r+1+e → Mark g a r s e d u j

/-- The preceding block and the source at long range have different jobs. -/
def Prev (g : Nat → Nat) (a r s f h : Nat) :=
  ∃ p, s=p+(a+r+1+f) ∧ Piece g a r p f h

structure Far (g : Nat → Nat) (a r b s e v : Nat) : Prop where
  floor : e≤v ∧ v≤r
  x : ∀ j, r<j → j<a+r+e → ¬(b≤s+j ∧ X g (s+j-b)=3)
  y : ∀ j, e≤j → j<r → ¬(b≤s+j ∧ Y g (s+j-b)=3)
  z : ∀ j, j<a+r+1+e → (b≤s+j ∧ Z g (s+j-b)=3 ↔ v≤j ∧ j<r+e)

theorem vacant (l : s+a+r+1≤b) : Far g a r b s 0 r := by
  constructor <;> intros <;> omega

theorem incoming (ar : 2≤a) (er : a+e≤r) (q : s+e=b+v)
    (h : Piece g a r v f d) (lim : a+d+e≤r+1)
    (before : ∀ j, j<e → ¬(b≤s+j ∧ Z g (s+j-b)=3)) :
    Far g a r b s e (e+d) := by
  obtain ⟨_,u,k⟩ := h
  have hit (j) (l : e≤j) (t : j<a+r+1+e) := k (j-e) (by omega)
  constructor
  · omega
  · intro j l t
    have x := (hit j (by omega) (by omega)).1
    rw [show v+(j-e)=s+j-b by omega] at x
    omega
  · intro j l t
    have y := (hit j l (by omega)).2.1
    rw [show v+(j-e)=s+j-b by omega] at y
    omega
  · intro j t
    by_cases l : j<e
    · have := before j l;omega
    have z := (hit j (by omega) t).2.2.1
    rw [show v+(j-e)=s+j-b by omega] at z
    omega

theorem forge (D : Game S g a r b) (pa : 2≤a) (er : a+e+f≤r)
    (pr : (s=0 ∧ e=0 ∧ f=0 ∧ h=0) ∨ Prev g a r s f h)
    (far : Far g a r b s e v) :
    ∃ d, Piece g a r s e d ∧ a+d+f≤r+1 ∧ (0<s → e<d) := by
  have lim : h+a≤r+1 := by
    rcases pr with ⟨_,_,_,rfl⟩|⟨p,_,k⟩
    · omega
    exact k.1
  have ve := far.floor
  let u := if s=0 then 0 else min (r-a-f) v
  let d := if s=0 then 0 else max (u+1) (h-1-f)
  have cond : (s=0 ∧ e=0 ∧ f=0 ∧ h=0 ∧ d=0 ∧ u=0) ∨
      (0<s ∧ u=min (r-a-f) v ∧ d=max (u+1) (h-1-f)) := by
    rcases pr with ⟨rfl,rfl,rfl,rfl⟩|⟨p,k,_⟩
    · left;simp [d,u]
    · right;simp [d,u,show s≠0 by omega];omega
  have sz : a+d+f≤r+1 ∧ (0<s → e<d) ∧ u+a+f≤r ∧ u≤d := by omega
  generalize hd : d = D0 at cond sz
  clear hd d
  generalize hu : u = U0 at cond sz
  clear hu u
  revert D0 U0
  intro d u cond sz
  have two : e≤d := by omega
  have wh (j) (jr : j<r) : (j<u ↔ j<d ∧ ¬(0<s ∧ r≤a+f+j ∧ j+1<r) ∧ j<v) := by
    rcases cond with h0|h0 <;> omega
  have zh (j) : (d≤j ↔ ¬((0<s ∧ j=0) ∨ (0<j ∧ j≤u) ∨ j+1+f<h)) := by
    rcases cond with h0|h0 <;> omega
  clear cond
  have prevZ (j) (l : j<a) : ¬(a≤s+j ∧ Z g (s+j-a)=3) := by
    rcases pr with ⟨rfl,_,_,_⟩|⟨p,k,_,t,w⟩
    · omega
    have z := (w (r+1+f+j) (by omega)).2.2.1
    rw [show s+j-a=p+(r+1+f+j) by omega];omega
  have prevLast : ¬(1≤s ∧ Y g (s-1)=3) ∧ ¬(1≤s ∧ Z g (s-1)=3) ∧
      (1≤s ∧ W g (s-1)=3 ↔ 0<s) := by
    rcases pr with ⟨rfl,_,_,_⟩|⟨p,k,_,t,w⟩
    · omega
    obtain ⟨_,y,z,w'⟩ := w (a+r+f) (by omega)
    rw [show s-1=p+(a+r+f) by omega];omega
  have prevXY (j) (l : j<r) :
      (r≤s+j ∧ X g (s+j-r)=3 ↔ j+1+f<h) ∧
      (r≤s+j ∧ Y g (s+j-r)=3 ↔ 0<s ∧ r≤a+f+j ∧ j+1<r) := by
    rcases pr with ⟨rfl,_,_,rfl⟩|⟨p,k,_,t,w⟩
    · omega
    obtain ⟨x,y,_,_⟩ := w (a+1+f+j) (by omega)
    rw [show s+j-r=p+(a+1+f+j) by omega];omega
  clear pr
  refine ⟨d,⟨by omega,u,?_⟩,sz.1,sz.2.1⟩
  intro j l
  induction j using Nat.strongRecOn with
  | ind j ih =>
    have lagA (k : a≤j) : (Z g (s+j-a)=3 ↔ a+d≤j ∧ j<a+r) ∧
        (W g (s+j-a)=3 ↔ j<a+u ∨ a+r+e≤j) := by
      obtain ⟨_,_,z,w⟩ := ih (j-a) (by omega) (by omega)
      rw [show s+j-a=s+(j-a) by omega];omega
    have lagR (k : r≤j) : (j<a+r+e → X g (s+j-r)=3) ∧ Y g (s+j-r)≠3 := by
      obtain ⟨x,y,_,_⟩ := ih (j-r) (by omega) (by omega)
      rw [show s+j-r=s+(j-r) by omega];omega
    have lagOne :
        (1≤s+j ∧ Y g (s+j-1)=3 ↔ r+1<j) ∧
        (1≤s+j ∧ Z g (s+j-1)=3 ↔ d<j ∧ j≤r) ∧
        (1≤s+j ∧ W g (s+j-1)=3 ↔ (0<s ∧ j=0) ∨ (0<j ∧ j≤u) ∨ r+e<j) := by
      by_cases k : j=0
      · subst j;simp only [Nat.add_zero];exact ⟨by simp [prevLast.1], by simp [prevLast.2.1], by simp [prevLast.2.2]⟩
      obtain ⟨_,y,z,w⟩ := ih (j-1) (by omega) (by omega)
      rw [show s+j-1=s+(j-1) by omega];omega
    clear prevLast
    obtain ⟨ly,lz,lw⟩ := lagOne
    have x : X g (s+j)=3 ↔ j<a+d := by
      clear lz lw
      rw [Dly.Game.bitX3 D]
      by_cases k : a≤j
      · have := (lagA k).1;omega
      have := prevZ j (by omega);omega
    have y : Y g (s+j)=3 ↔ r<j ∧ j<a+r+e := by
      clear ly lw
      rw [Dly.Game.bitY3 D]
      by_cases k : a≤j
      · have w := (lagA k).2
        by_cases j0 : r<j ∧ j<a+r+e
        · have := far.x j j0.1 j0.2;omega
        omega
      omega
    have z : Z g (s+j)=3 ↔ d≤j ∧ j<r := by
      clear ly lz x
      rw [Dly.Game.bitZ3 D]
      by_cases k : r≤j
      · by_cases t : j<a+r+e
        · have := (lagR k).1 t;omega
        omega
      rw [lw,y,(prevXY j (by omega)).1,zh j]
      by_cases m : j<e
      · have hi := zh j; omega
      have small : j<r := by omega
      simp only [far.y j (by omega) small, show ¬r<j by omega, show ¬r+e<j by omega,
        small, false_and, or_false, false_or, and_true,or_assoc]
    refine ⟨x,y,z,?_⟩
    clear ly lz lw x y
    rw [Dly.Game.bitW3 D, far.z j l]
    by_cases k : r≤j
    · have := (lagR k).2
      have high := ve.2
      omega
    rw [(prevXY j (by omega)).2,z,wh j (by omega)]
    omega
end Bands
end Cls
