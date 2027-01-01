import Diagonal
namespace Dly
open PureGame PureGame.Rigidity Delay Seven ZSix
set_option maxHeartbeats 2400000
variable {S : Nat → Prop} {g : Nat → Nat} {a r b i j k m d n t h : Nat}

theorem eastV (D : Mixed11 S g a r b) (pa : 2≤a) (ar : a≤r)
    (p : Pure g (13*(a+r+b+1))) : b+1=a+r ∨ Long a r b := by
  have pb := D.hb
  by_cases e : b=1
  · subst b
    by_cases t : a=r
    · exact .inr (.inl ⟨pa,t.symm,rfl⟩)
    exact False.elim (eastOne D (by omega) pa)
  have h := D.strip pa (by omega) (by omega)
  by_cases al : b+1=a+r
  · exact .inl al
  by_cases l : b=a+r
  · exact False.elim (noLine D ar pa l)
  have big : a+r<b := by omega
  have cuts := vCut D ar pa big p
  let J := a+r+1
  have m : r-a+1≤b%J ∧ b%J≤r-a+2 ∧ b%J<r := cuts
  have low : J<b := by
    by_cases z : b=J
    · rw [z,Nat.mod_self] at m;omega
    unfold J at *;omega
  by_cases t : a=r
  · subst r;exact False.elim (squareStop D pa low p)
  have hi : b≤2*J+1 := cap D pa (by omega) p
  have up : b<2*J := by
    by_cases u : 2*J≤b
    · have y : b%J=b-2*J := by
        rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_sub_mod (by omega : J≤b-J),
          Nat.mod_eq_of_lt (by unfold J at *;omega : b-J-J<J)]
        omega
      omega
    omega
  have cm : b%J=b-J := by rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
  right;right;right;unfold J at *;omega

theorem allLong (D : Game S g a r b) :
    Pure g (13*(a+r+b+1)) ↔ b+1=a+r ∨ Long a r b := by
  constructor
  · intro p
    have f := D.mixed p
    by_cases al : b+1=a+r
    · exact .inl al
    by_cases ra : r<a
    · rcases westNecessary f ra with h|⟨m,u,v⟩
      · have s := (FifthMask.longSpec f al p).1.2 _ (asTail (D.shortPure ra h))
        have := D.pr;omega
      exact .inr (.inr (.inl ⟨m,ra,u,v⟩))
    have := D.pa
    by_cases t : a=1
    · subst a;have := unitA f;omega
    exact eastV f (by omega) (by omega) p
  rintro (h|m)
  · have v := D.aligned h
    rw [show 13*(a+r+b+1)=13*(a+r)+13*(a+r) by omega]
    exact ⟨by omega,fun n => by rw [←Nat.add_assoc,v.2,v.2]⟩
  exact (exactLong D m).1

theorem eastRegion (D : Mixed11 S g a r b) (u : ¬Tail g (13*(b+1)))
    (v : ¬Tail g (13*(a+r+b+1))) :
    2≤a ∧ a≤r ∧ a+r+1≤b ∧ b%(a+r+1)≠r ∧
    (a<r → b≠2*r+2 ∧ (3≤a → b≠2*r+3)) := by
  have G := gameOf D
  have nu : ¬(b+1=a+r ∨ r<a ∧ b%(a+r+1)=a+r-1) :=
    fun t => u (asTail ((allShort G).mpr t))
  have nv : ¬Long a r b := fun t => v (asTail ((allLong G).mpr (.inr t)))
  have pa : 2≤a := by
    have := D.ha.1
    by_cases e : a=1
    · subst a;have := unitA D;omega
    omega
  have ar : a≤r := by
    by_cases ra : r<a
    · rcases westNecessary D ra with e|⟨h,l,m⟩
      · exact False.elim (nu (.inr ⟨ra,e⟩))
      exact False.elim (nv (.inr (.inl ⟨h,ra,l,m⟩)))
    omega
  have b2 : 2≤b := by
    have := D.hb
    by_cases e : b=1
    · subst b
      by_cases t : a<r
      · exact False.elim (eastOne D t pa)
      exact False.elim (nv (.inl ⟨pa,by omega,rfl⟩))
    omega
  have ne : b+1≠a+r := fun t => nu (.inl t)
  have strip := D.strip pa (by omega) b2
  have notline : b≠a+r := noLine D ar pa
  refine ⟨pa,ar,by omega,eastDeath D pa ar (by omega),fun lt => ?_⟩
  exact ⟨fun e => nv (.inr (.inr (.inl ⟨pa,lt,e⟩))),
    fun h e => nv (.inr (.inr (.inr ⟨h,lt,e⟩)))⟩
end Dly
