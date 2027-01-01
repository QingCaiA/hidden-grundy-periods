import ShortOrdinary
namespace Dly
open PureGame PureGame.Rigidity Delay Seven ZSix
set_option maxHeartbeats 2400000
variable {S : Nat → Prop} {g : Nat → Nat} {a r b i j k m d n t h : Nat}

theorem westNecessary (D : Mixed11 S g a r b) (ra : r<a) :
    b%(a+r+1)=a+r-1 ∨ (2≤r ∧ 1<b ∧ b%(a+r+1)=1) := by
  let m := b%(a+r+1)
  have pr := D.hr
  have pb := D.hb
  have ml : m≤b := Nat.mod_le _ _
  have ms : m<a+r+1 := Nat.mod_lt _ (by omega)
  change m=a+r-1 ∨ (2≤r ∧ 1<b ∧ m=1)
  by_cases e : m=a+r-1
  · exact .inl e
  right
  by_cases l : m=0
  · exact False.elim (noZero D ra l)
  by_cases u : m=a+r
  · exact False.elim (minusOne D ra u)
  by_cases f : m=1 ∧ 2≤r
  · by_cases tiny : b=1
    · subst b;exact False.elim (oneB D ra f.2)
    exact ⟨f.2,by omega,f.1⟩
  have rm : r≤m := by
    by_cases h : 2≤r
    · have t := D.gapMod ra h;unfold m at *;omega
    omega
  by_cases cut : m<a
  · exact False.elim (vanish D ra rm cut)
  let d := m-a
  have dr : d+2≤r := by unfold d;omega
  have r2 : 2≤r := by omega
  have e' : m=a+d := by unfold d;omega
  by_cases late : a+r+1≤b
  · have t := FifthMask.gap D ra late e
    have k := Nat.mod_add_div b (a+r+1)
    let j := b/(a+r+1)
    have eq : b=j*(a+r+1)+a+d := by rw [Nat.mul_comm];unfold j m at *;omega
    have pos : 0<j := by
      by_cases q : j=0
      · rw [q,Nat.zero_mul] at eq;omega
      exact Nat.pos_of_ne_zero q
    exact False.elim (Train.impossible D ra pos eq (by unfold m at *;omega) dr)
  have mb : m=b := Nat.mod_eq_of_lt (by omega)
  have := D.gapMod ra r2
  exact False.elim (unitBlock D ra (show b=a+d by omega) (by unfold m at *;omega) dr)

/-- Exact classification for the whole open half-plane, before assuming purity. -/
theorem westIff (D : Game S g a r b) (ra : r<a) :
    (∃ p, Pure g p) ↔ b%(a+r+1)=a+r-1 ∨ (2≤r ∧ 1<b ∧ b%(a+r+1)=1) := by
  constructor
  · rintro ⟨p,h⟩;exact westNecessary (D.mixed h) ra
  rintro (m|⟨h,u,m⟩)
  · exact ⟨_,D.shortPure ra m⟩
  exact ⟨_,west D h ra u m⟩

theorem shortSpec (D : Game S g a r b)
    (h : b+1=a+r ∨ r<a ∧ b%(a+r+1)=a+r-1) :
    Pure g (13*(b+1)) ∧ Spec g (13*(b+1)) 0 := by
  have p : Pure g (13*(b+1)) := by
    rcases h with e|⟨ra,m⟩
    · rw [e];exact D.aligned e
    exact D.shortPure ra m
  exact ⟨p,FifthMask.shortSpec (D.mixed p) p⟩

theorem westSpec (D : Game S g a r b) (ra : r<a) {p} (h : Pure g p) :
    Spec g (if b%(a+r+1)=1 then 13*(a+r+b+1) else 13*(b+1)) 0 := by
  rcases westNecessary (D.mixed h) ra with m|⟨v,l,m⟩
  · have := D.pr
    rw [ite_eq_right (by omega)]
    exact (shortSpec D (.inr ⟨ra,m⟩)).2
  rw [ite_eq_left m]
  exact (exactLong D (.inr (.inl ⟨v,ra,l,m⟩))).2

theorem unitIff (D : Game S g 1 r b) : (∃ p, Pure g p) ↔ b=r := by
  constructor
  · rintro ⟨p,h⟩;exact unitA (D.mixed h)
  intro h;exact ⟨_,D.aligned (by omega)⟩
end Dly
