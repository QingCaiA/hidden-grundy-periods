import Tiling
namespace Cls
namespace Tile
open Dly ZSix
set_option maxHeartbeats 1100000
variable {S : Nat → Prop} {g : Nat → Nat} {a r u q i s b T : Nat}

def tag (a r T q : Nat) :=
  if q=T then 3 else if q=0 then 0 else if q=a+r+1 then 1 else 2

def Band (g : Nat → Nat) (a r u T s : Nat) :=
  ∀ q, (a+r+1) ∣ q → q≤T → Full g a r u (s+q) (tag a r T q)

structure Setup (a r u T b : Nat) : Prop where
  ok : Sound a r u
  step : b=T+(r-a+u)
  steps : a+r+1 ∣ T
  size : a+r+1≤T
  more : a<r → 2*(a+r+1)≤T

theorem nextBlock (D : Game S g a r b) (st : Setup a r u T b)
    (prev : s=0 ∨ ∃ t, s=t+(b+(a+r+1)) ∧ Band g a r u T t) :
    Band g a r u T s := by
  have sz := st.size
  have more := st.more
  have e := st.step
  obtain ⟨pa,ar,pu,uu,ua⟩ := st.ok
  intro q
  induction q using Nat.strongRecOn with
  | ind q ih =>
    intro dv lim
    have sep : q=T ∨ q+(a+r+1)≤T := by
      by_cases eq : q=T
      · exact .inl eq
      have := Nat.le_of_dvd (by omega) (Nat.dvd_sub st.steps dv)
      omega
    let P := if q=0 then (if s=0 then 4 else 3) else tag a r T (q-(a+r+1))
    let N := if q=T then 0 else if s=0 then 4 else tag a r T (q+(a+r+1))
    let O := if s=0 then 4 else 3
    have steps : q=0 ∨ q=a+r+1 ∨ 2*(a+r+1)≤q := by
      by_cases z : q=0
      · exact .inl z
      have := Nat.le_of_dvd (by omega) dv
      by_cases y : q=a+r+1
      · omega
      have := Nat.le_of_dvd (by omega) (Nat.dvd_sub dv (Nat.dvd_refl _))
      omega
    have sc : Shape a r P (tag a r T q) N O := by
      unfold P N O tag Shape
      repeat first | omega | split
    apply build D st.ok sc
    · by_cases z : q=0
      · subst q
        rcases prev with rfl|⟨t,ts,c⟩
        · exact .inl ⟨rfl,rfl⟩
        have sp : s≠0 := by omega
        have p := c T st.steps (Nat.le_refl _)
        simp only [tag,ite_true] at p
        simp [P,sp]
        exact .inr ⟨_,by simp [len,extra];omega,p⟩
      have h := Nat.le_of_dvd (by omega) dv
      have f := ih (q-(a+r+1)) (by omega) (Nat.dvd_sub dv (Nat.dvd_refl _)) (by omega)
      rw [show P=tag a r T (q-(a+r+1)) by simp [P,z]]
      have t : tag a r T (q-(a+r+1))≠3 := by
        unfold tag
        repeat first | omega | split
      exact .inr ⟨_,by simp [len,extra,t];omega,f⟩
    by_cases last : q=T
    · subst q
      obtain h := ih 0 (by omega) (Nat.dvd_zero _) (by omega)
      have t0 : tag a r T 0=0 := by simp [tag,show 0≠T by omega]
      have f : tag a r T T=3 := by simp [tag]
      have n : N=0 := by simp [N]
      rw [t0,Nat.add_zero] at h
      rw [f,n]
      refine ⟨.inr ⟨s,by simp [extra];omega,h⟩,?_⟩
      rcases prev with rfl|⟨t,ts,c⟩
      · exact .inr (.inl ⟨rfl,by simp [extra];omega⟩)
      have o : O=3 := by simp [O,show s≠0 by omega]
      rw [o]
      exact .inr (.inr ⟨rfl,by simp [extra],t+T,by omega,by rw [← f];exact c T st.steps (Nat.le_refl _)⟩)
    have t : tag a r T q≠3 := by
      unfold tag
      repeat first | omega | split
    have z : extra a r u (tag a r T q)=0 := by simp [extra,t]
    refine ⟨?_,.inl z⟩
    rcases prev with rfl|⟨v,sv,c⟩
    · exact .inl ⟨by simp [N,last],by unfold len;rw [z];omega⟩
    have h := c (q+(a+r+1)) (Nat.dvd_add dv (Nat.dvd_refl _)) (by omega)
    have n : N=tag a r T (q+(a+r+1)) := by simp [N,last,show s≠0 by omega]
    rw [n]
    exact .inr ⟨_,by omega,h⟩

theorem orbit (D : Game S g a r b) (st : Setup a r u T b) (k : Nat) :
    Band g a r u T ((b+(a+r+1))*k) := by
  induction k with
  | zero => exact nextBlock D st (.inl (Nat.mul_zero _))
  | succ k ih => exact nextBlock D st (.inr ⟨_,Nat.mul_succ _ _,ih⟩)
end Tile
end Cls
