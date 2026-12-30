import Mixed

namespace Seven
open PureGame Delay

theorem phaseShift {a b : Nat} (ha : 0<a) :
    (∀ i, phase a (i+b)=phase a i) ↔ 2*a ∣ b := by
  have twice (i) : phase a (i+2*a)=phase a i := by
    rw [show i+2*a=i+a+a by omega,swap ha,swap ha]
    have := bits a i
    omega
  have mul (k i) : phase a (i+2*a*k)=phase a i :=
    times (show From (phase a) (2*a) 0 from fun n _ => twice n) k i (by omega)
  constructor
  · intro h
    let d := b%(2*a)
    have lt : d<2*a := Nat.mod_lt _ (by omega)
    have per (i) : phase a (i+d)=phase a i := by
      rw [← mul (b/(2*a)) (i+d),Nat.add_assoc]
      unfold d
      rw [Nat.mod_add_div,h]
    apply Nat.dvd_of_mod_eq_zero
    change d=0
    by_cases z : d=0
    · exact z
    by_cases s : d<a
    · have u := per (a-d)
      rw [Nat.sub_add_cancel (by omega),start (show a-d<a by omega)] at u
      have v := swap ha 0
      rw [start ha,Nat.zero_add] at v
      omega
    have u := per 0
    rw [start ha,Nat.zero_add] at u
    have v := swap ha (d-a)
    rw [Nat.sub_add_cancel (by omega),start (show d-a<a by omega)] at v
    omega
  rintro ⟨k,rfl⟩
  exact mul k

/-- Arithmetic expansion test. In particular every inert residue is included. -/
def Fits (a t : Nat) :=
  t%13 ∈ [3,5,8,10] ∨
  (∃ b, (t=13*b+2 ∨ t+2=13*b) ∧ 2*a ∣ b) ∨
  (∃ b, (t=13*b+4 ∨ t+4=13*b) ∧ 2*a ∣ (b+a))

theorem cleanAll {a t} (ha : 0<a) (h : Clean a t) (x) :
    Flip.g a x≠Flip.g a (x+t) := by
  have f := Flip.pure ha
  have v := h (x%(26*a)) (Nat.mod_lt _ f.1)
  rwa [← PureGame.Rigidity.pure_mod f (x%(26*a)+t),Nat.mod_add_mod,
    PureGame.Rigidity.pure_mod f,PureGame.Rigidity.pure_mod f] at v

set_option maxHeartbeats 1800000

theorem arithmetic {a t} (ha : 0<a) (sf : t%13 ∉ [0,1,6,7,12]) :
    Clean a t ↔ Fits a t := by
  constructor
  · intro h
    have diff (i b r c : Nat) (hr : Live r) (hc : Live c) (e : r+t=13*b+c) :
        (if r=6 ∨ r=10 then phase a i else 7-phase a i) ≠
        (if c=6 ∨ c=10 then phase a (i+b) else 7-phase a (i+b)) := by
      have u := cleanAll ha h (13*i+r)
      rwa [show 13*i+r+t=13*(i+b)+c by omega,read _ _ _ hr,read _ _ _ hc] at u
    have forms : t%13 ∈ [3,5,8,10] ∨
        (∃ b, t=13*b+2 ∨ t+2=13*b) ∨ (∃ b, t=13*b+4 ∨ t+4=13*b) := by
      simp at sf
      by_cases u : t%13 ∈ [3,5,8,10]
      · exact .inl u
      simp at u
      by_cases v : t%13=2
      · exact .inr (.inl ⟨t/13,.inl (by omega)⟩)
      by_cases w : t%13=11
      · exact .inr (.inl ⟨t/13+1,.inr (by omega)⟩)
      by_cases z : t%13=4
      · exact .inr (.inr ⟨t/13,.inl (by omega)⟩)
      exact .inr (.inr ⟨t/13+1,.inr (by omega)⟩)
    rcases forms with u|⟨b,v⟩|⟨b,v⟩
    · exact .inl u
    · refine .inr (.inl ⟨b,v,(phaseShift ha).mp ?_⟩)
      intro i
      have := bits a i
      have := bits a (i+b)
      rcases v with v|v
      · have ne : phase a i≠7-phase a (i+b) :=
          diff i b 6 8 (by unfold Live;decide) (by unfold Live;decide) (by omega)
        omega
      have ne : 7-phase a i≠phase a (i+b) :=
        diff i b 8 6 (by unfold Live;decide) (by unfold Live;decide) (by omega)
      omega
    refine .inr (.inr ⟨b,v,(phaseShift ha).mp ?_⟩)
    intro i
    rw [← Nat.add_assoc,swap ha]
    have := bits a i
    have := bits a (i+b)
    have ne : phase a i≠phase a (i+b) := by
      rcases v with v|v
      · exact diff i b 6 10 (by unfold Live;decide) (by unfold Live;decide) (by omega)
      exact diff i b 10 6 (by unfold Live;decide) (by unfold Live;decide) (by omega)
    omega
  intro h x _ eq
  obtain ⟨hr,hc⟩ := live_conflict sf rfl eq
  let i := x/13
  let r := x%13
  let j := (x+t)/13
  let c := (x+t)%13
  have xr : 13*i+r=x := Nat.div_add_mod x 13
  have yc : 13*j+c=x+t := Nat.div_add_mod (x+t) 13
  rw [← yc,← xr,read _ _ _ hr,read _ _ _ hc] at eq
  change Live r at hr
  change Live c at hc
  have e : 13*i+r+t=13*j+c := by omega
  clear xr yc
  rcases h with inert|⟨b,u,k⟩|⟨b,u,k⟩
  · simp at inert
    unfold Live at hr hc
    omega
  · have ji : j=i+b := by unfold Live at hr hc;omega
    rw [ji,(phaseShift ha).mpr k] at eq
    have := bits a i
    unfold Live at hr hc
    split at eq <;> split at eq <;> omega
  have ji : j=i+b := by unfold Live at hr hc;omega
  have z := (phaseShift ha).mpr k i
  rw [← Nat.add_assoc,swap ha,← ji] at z
  have := bits a i
  have := bits a j
  unfold Live at hr hc
  split at eq <;> split at eq <;> omega

end Seven
