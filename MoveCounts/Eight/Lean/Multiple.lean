import SeedLift

namespace Oct
open PureGame PureGame.Rigidity Delay Height13 Seven

namespace Grid
variable {g : Nat → Nat} {d a b : Nat}

theorem aligned (G : Grid g d a b) (ab : a<b) (st : Static g)
    (db : a ∣ b) (dd : a ∣ d) : Pure g (13*a) := by
  have pos := G.aa
  have ld (i) (z : a∣i) (hi : 0<i) : a≤i := Nat.le_of_dvd hi z
  have key (i : Nat) : (X g i = if a∣i then 2 else 4) ∧
      (0<i → Z g i = if a∣i then 4 else 2) := by
    induction i using Nat.strongRecOn with
    | ind i ih =>
      by_cases zi : i=0
      · subst i
        exact ⟨by simp [G.start],by omega⟩
      have hi : 0<i := by omega
      have zz : Z g i = if a∣i then 4 else 2 := by
        have zz := G.second i hi
        split
        next h =>
          have l := ld i h hi
          have t := (G.across (i-a)).1
          rw [Nat.sub_add_cancel l,(ih _ (by omega)).1,ite_eq_left (Nat.dvd_sub h (Nat.dvd_refl a))] at t
          by_cases eq : Z g i=4
          · exact eq
          rcases G.right i 4 hi (by decide) (by omega) with ⟨_,r⟩|⟨_,r⟩
          · rw [(ih _ (by omega)).1,ite_eq_left (Nat.dvd_sub h (Nat.dvd_refl a))] at r
            omega
          rw [(ih _ (by omega)).1,ite_eq_left (Nat.dvd_sub h db)] at r
          omega
        next h =>
          by_cases eq : Z g i=2
          · exact eq
          rcases G.right i 2 hi (.inl rfl) (by omega) with ⟨l,r⟩|⟨l,r⟩
          · rw [(ih _ (by omega)).1] at r
            split at r
            next u => exact False.elim (h (by simpa [Nat.sub_add_cancel l] using Nat.dvd_add u (Nat.dvd_refl a)))
            omega
          rw [(ih _ (by omega)).1] at r
          split at r
          next u => exact False.elim (h (by simpa [Nat.sub_add_cancel l] using Nat.dvd_add u db))
          omega
      refine ⟨?_,fun _ => zz⟩
      have w := (G.wall i hi).1
      have h := G.first i
      have hd := G.da
      split at zz
      next m =>
        rw [ite_eq_left m]
        by_cases eq : X g i=2
        · exact eq
        rcases G.left i 2 (.inl rfl) (by omega) with ⟨_,r⟩|⟨l,r⟩
        · omega
        rw [(ih _ (by omega)).2 (by omega),ite_eq_left (Nat.dvd_sub m dd)] at r
        omega
      next m =>
        rw [ite_eq_right m]
        by_cases eq : X g i=4
        · exact eq
        rcases G.left i 4 (by decide) (by omega) with ⟨_,r⟩|⟨l,r⟩
        · omega
        rw [(ih _ (by omega)).2 (by omega)] at r
        split at r
        next u => exact False.elim (m (by simpa [Nat.sub_add_cancel (Nat.le_of_lt l)] using Nat.dvd_add u dd))
        omega
  have div (i) : a∣i+a ↔ a∣i := by
    constructor
    · intro h
      simpa using Nat.dvd_sub h (Nat.dvd_refl a)
    exact fun h => Nat.dvd_add h (Nat.dvd_refl a)
  refine ⟨by omega,fun i => ?_⟩
  by_cases x : i%13=5
  · have t : X g (i/13+a)=X g (i/13) := by simp only [(key _).1,div]
    unfold X at t
    rwa [show 13*(i/13+a)+5=i+13*a by omega,show 13*(i/13)+5=i by omega] at t
  by_cases y : i%13=12
  · have t : Z g (i/13+1+a)=Z g (i/13+1) := by
      rw [(key _).2 (by omega),(key _).2 (by omega)]
      simp only [div]
    unfold Z at t
    rwa [show 13*(i/13+1+a)-1=i+13*a by omega,show 13*(i/13+1)-1=i by omega] at t
  rw [st i x y,st _ (by omega) (by omega),show (i+13*a)%13=i%13 by omega]

theorem multiple (G : Grid g d a b) (ab : a<b) (st : Static g) :
    b ∣ a+d ∨ Pure g (13*a) := by
  have e := SeedLift.forced G ab
  obtain ⟨i,j,l⟩ := (G.seedTest ab).mp e
  cases i with
  | zero =>
    left
    exact ⟨j,by rw [Nat.zero_mul,Nat.zero_add,Nat.mul_comm] at l;exact l⟩
  | succ i =>
    rw [Nat.succ_mul] at l
    have h := G.front (i:=d) (by omega) ⟨i,j,by omega⟩
    have w : X g (b+d)=2 := by
      by_cases z : X g (b+d)=2
      · exact z
      have := G.first (b+d)
      have u := (G.across 0).2
      rw [G.start,Nat.zero_add] at u
      have v := (G.across d).2
      rw [h,Nat.add_comm d b] at v
      have t := G.left (b+d) 2 (.inl rfl) (by omega)
      rw [show b+d-d=b by omega] at t
      omega
    rw [show b+d=b-a+(a+d) by omega,G.lock e] at w
    obtain ⟨r,s,f⟩ := G.segment _ w
    have ha := G.aa
    have zero : s=0 := by
      by_cases z : s=0
      · exact z
      have := Nat.le_mul_of_pos_left b (show 0<s by omega)
      omega
    rw [zero,Nat.zero_mul] at f
    have db : a ∣ b := ⟨r+1,by rw [Nat.mul_comm,Nat.succ_mul];omega⟩
    have dd : a ∣ d := by
      rw [show d=i*a+j*b by omega]
      exact Nat.dvd_add (Nat.dvd_mul_left a i) (Nat.dvd_trans db (Nat.dvd_mul_left b j))
    exact .inr (G.aligned ab st db dd)
end Grid
end Oct
