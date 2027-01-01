import EastEnd
import DlyResult
namespace Cls
open PureGame Delay Seven ZSix Dly
noncomputable section
set_option maxHeartbeats 1300000
variable {S : Nat → Prop} {g : Nat → Nat} {a r b p M k c : Nat} {W : Nat → Prop}

def Short (a r b : Nat) :=
  b+1=a+r ∨ r<a ∧ b%(a+r+1)=a+r-1

theorem eastEmpty : ¬ Dly.East S g := by
  rintro ⟨a,r,b,D,_,_,_,_,_,_,_,_,pa,ar,big,m,off⟩
  exact Last.east D pa ar big m off

theorem complete (D : Game S g a r b) :
    (∃ p, Pure g p) ↔ Short a r b ∨ Dly.Long a r b := by
  constructor
  · rintro ⟨p,t⟩
    have G := D.mixed t
    have full (d) (h : Tail g d) : Pure g d := by
      obtain ⟨l,n,f⟩ := h
      have w := pull (show From g p 0 from fun i _ => t.2 i) t.1
        (show From g d n from f)
      exact ⟨l,fun i => w i (Nat.zero_le _)⟩
    by_cases short : Tail g (13*(b+1))
    · exact .inl ((allShort D).mp (full _ short))
    by_cases long : Tail g (13*(a+r+b+1))
    · rcases (allLong D).mp (full _ long) with e|e
      · exact .inl (.inl e)
      exact .inr e
    obtain ⟨u,v,x,y,z⟩ := eastRegion G short long
    exact False.elim (Last.east G u v x y z)
  rintro (s|l)
  · exact ⟨_,(shortSpec D s).1⟩
  exact ⟨_,(exactLong D l).1⟩

theorem classification (D : Game S g a r b) :
    (∃ p, Pure g p) ↔
    (Short a r b ∧ Pure g (13*(b+1)) ∧ Spec g (13*(b+1)) 0) ∨
    (Dly.Long a r b ∧ Pure g (13*(a+r+b+1)) ∧ Spec g (13*(a+r+b+1)) 0) := by
  refine ⟨fun h => ?_,?_⟩
  · rcases (complete D).mp h with s|l
    · exact .inl ⟨s,shortSpec D s⟩
    exact .inr ⟨l,exactLong D l⟩
  rintro (⟨_,z,_⟩|⟨_,z,_⟩) <;> exact ⟨_,z⟩

theorem allShifts (D : Game S g a r b) (pos : 0<p) :
    Pure g p ↔ (Short a r b ∧ 13*(b+1) ∣ p) ∨
      (Dly.Long a r b ∧ 13*(a+r+b+1) ∣ p) := by
  constructor
  · intro f
    rcases (classification D).mp ⟨p,f⟩ with ⟨s,_,l⟩|⟨s,_,l⟩
    · exact .inl ⟨s,divides l.1 (asTail f)⟩
    exact .inr ⟨s,divides l.1 (asTail f)⟩
  rintro (⟨s,h⟩|⟨s,h⟩)
  · exact ⟨pos,fun i => ((exact_shifts (shortSpec D s).2 p 0).mpr ⟨pos,h,Nat.le_refl _⟩).2 i (Nat.zero_le _)⟩
  exact ⟨pos,fun i => ((exact_shifts (exactLong D s).2 p 0).mpr ⟨pos,h,Nat.le_refl _⟩).2 i (Nat.zero_le _)⟩

theorem linear (D : Game S g a r b) (pu : Pure g p) (least : Least g p)
    (ub : ∀ s, S s → s≤M) : p ≤ 2*M+18 := by
  have G := D.mixed pu
  have x := ub _ G.su
  have y := ub _ G.sv
  rcases (classification D).mp ⟨p,pu⟩ with ⟨_,s,_⟩|⟨l,s,_⟩
  · have := least.2 _ (asTail s);omega
  have z := least.2 _ (asTail s)
  rcases l with ⟨_,_,_⟩|⟨_,_,_,m⟩|⟨_,_,_⟩|⟨_,_,_⟩
  · omega
  · by_cases small : b<a+r+1
    · rw [Nat.mod_eq_of_lt small] at m;omega
    omega
  · omega
  omega

theorem sharp (D : Game S g a a 1) (pa : 2≤a) :
    S (13*a+4) ∧ (∀ s, S s → s≤13*a+4) ∧ Pure g (2*(13*a+4)+18) ∧
      Spec g (2*(13*a+4)+18) 0 := by
  have z := exactLong D (.inl ⟨pa,rfl,rfl⟩)
  rw [show 2*(13*a+4)+18=13*(a+a+1+1) by omega]
  refine ⟨(D.mixed z.1).su,?_,z⟩
  intro s m
  have := (D.tab s).mp m
  simp [eleven] at this
  omega

theorem noEight (W : Nat → Prop) (c : Nat) : ¬Delay.Hides W 8 c := by
  intro h
  obtain ⟨_,_,_,_,z⟩ := (Dly.main W c).mp h
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,east⟩ := z 0
  exact eastEmpty east

theorem nine (h : Delay.Hides W k c) : 9≤k := by
  have lb := Seven.eight h
  have ne : k≠8 := by intro e;subst k;exact noEight _ _ h
  omega
end
end Cls
