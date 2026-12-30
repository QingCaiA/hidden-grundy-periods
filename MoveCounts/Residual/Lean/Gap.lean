import FourGrid

namespace Oct
open PureGame PureGame.Rigidity Delay Height13 Seven

def Span (a b n : Nat) := ∃ j k, n=j*a+k*b

namespace Grid
variable {g : Nat → Nat} {d a b : Nat}

theorem segment (G : Grid g d a b) (i : Nat) (h : X g i=2) : Span a b i := by
  have ha := G.aa
  have hb := G.bb
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases z : i=0
    · exact ⟨0,0,by simp [z]⟩
    rcases G.route (by omega) h with ⟨j,e⟩|⟨j,e⟩
    · obtain ⟨r,s,t⟩ := ih _ (by omega) e
      exact ⟨r+1,s,by rw [Nat.succ_mul];omega⟩
    obtain ⟨r,s,t⟩ := ih _ (by omega) e
    exact ⟨r,s+1,by rw [Nat.succ_mul];omega⟩

theorem front (G : Grid g d a b) {i} (le : i≤d) (sp : Span a b i) : X g i=2 := by
  have ha := G.aa
  have hb := G.bb
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases z : X g i=2
    · exact z
    have := G.first i
    have e : 0<i ∧ Z g i=2 := (G.left i 2 (.inl rfl) (by omega)).resolve_right (by omega)
    obtain ⟨j,k,t⟩ := sp
    cases j with
    | succ j =>
      rw [Nat.succ_mul] at t
      have r := ih (i-a) (by omega) (by omega) ⟨j,k,by omega⟩
      have h := (G.across (i-a)).1
      rw [show i-a+a=i by omega] at h
      omega
    | zero =>
      cases k with
      | zero => simp at t;omega
      | succ k =>
        rw [Nat.succ_mul] at t
        have r := ih (i-b) (by omega) (by omega) ⟨0,k,by omega⟩
        have h := (G.across (i-b)).2
        rw [show i-b+b=i by omega] at h
        omega

theorem seedTest (G : Grid g d a b) (ab : a<b) :
    X g (a+d)=2 ↔ Span a b (a+d) := by
  refine ⟨G.segment _,?_⟩
  intro h
  by_cases z : X g (a+d)=2
  · exact z
  have := G.first (a+d)
  have ha := G.aa
  have v := (G.across 0).1
  rw [G.start,Nat.zero_add] at v
  have e : Z g (a+d)=2 := by
    have s := G.left (a+d) 2 (.inl rfl) (by omega)
    rw [show a+d-d=a by omega] at s
    omega
  obtain ⟨j,k,t⟩ := h
  cases j with
  | succ j =>
    rw [Nat.succ_mul] at t
    have r := G.front (i:=d) (by omega) ⟨j,k,by omega⟩
    have h := (G.across d).1
    rw [Nat.add_comm d a] at h
    omega
  | zero =>
    cases k with
    | zero => simp at t;omega
    | succ k =>
      rw [Nat.succ_mul] at t
      have r := G.front (i:=a+d-b) (by omega) ⟨0,k,by omega⟩
      have h := (G.across (a+d-b)).2
      rw [show a+d-b+b=a+d by omega] at h
      omega

end Grid
end Oct
