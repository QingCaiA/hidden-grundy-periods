import Branches
import FirstEnd
import FifthEnd
import LockBoth
noncomputable section
namespace ZSix
open PureGame PureGame.Rigidity Delay Seven Oct
set_option maxHeartbeats 3500000

variable {S : Nat → Prop} {g : Nat → Nat} {a b r u v p M : Nat}

def OneLeft (S : Nat → Prop) (g : Nat → Nat) : Prop :=
  ∃ a r b, PlusTwo S g a r b (13*b-4) ∧ a<r ∧ b≠a+r ∧ b%(2*(a+r))≠a ∧
    (∀ i, i<b → b≤i+a → X g i=3 ∨ Z g i=3)

def TwoLeft (S : Nat → Prop) (g : Nat → Nat) : Prop :=
  ∃ a r b, PlusTwo S g a r b (13*b-2) ∧ a<r ∧ ¬Band g a b ∧
    (∃ c, 0<c ∧ c<a ∧ (b+c)%(2*(a+r))=0) ∧
    (∀ i, i<b → b≤i+a → X g i=3 → Z g i=4) ∧
    (∀ i, i<b → b≤i+a → b≤i+r → Z g i=3 → W g (i+r-b)=3)

def FiveLeft (S : Nat → Prop) (g : Nat → Nat) : Prop :=
  ∃ a r b, Mixed11 S g a r b ∧ b+1≠a+r ∧
    (2≤a → 2≤r → 2≤b → a+r≤b ∨ 2*r≤b) ∧
    (∀ d, 1≤d → d<r → d<b → ¬(Y g (b-d)=4 ∧ Z g (b-d-1)=3)) ∧
    (r<a → b%(a+r+1)≠a+r-1 ∧
      (2≤r → b%(a+r+1)≤1 ∨ 2*r≤b%(a+r+1)))

theorem cutOne (D : PlusTwo S g a r b (13*b-4)) (no : ∀ i j, ¬Aligned8.rule S i j) :
    OneLeft S g := by
  have ne : b≠a+r := by
    rintro e
    exact no a r ⟨D.ha.1,D.hr,by rw [←e];exact D.ps⟩
  have ra : a<r := Nat.lt_of_not_ge fun h => ne (D.one h)
  have mod : b%(2*(a+r))≠a := by
    intro h
    have t := D.hb
    have l : 2*(a+r)≤b := by
      by_cases e : b<2*(a+r)
      · rw [Nat.mod_eq_of_lt e] at h;omega
      omega
    exact D.inert l (.inr ⟨rfl,h⟩)
  exact ⟨a,r,b,D,ra,ne,mod,fun _ h k => D.firstWindow rfl h k⟩

theorem cutTwo (D : PlusTwo S g a r b (13*b-2)) (least : Least g p)
    (ub : ∀ s, S s → s≤M) (big : 3*M<p) : TwoLeft S g := by
  have pa := D.ha.1;have pr := D.hr;have ab := D.hb
  have no (q : Pure g (13*(b+r))) : False := by
    have := ub _ D.su;have := ub _ D.sv
    have := least.2 _ (asTail q)
    omega
  have ra : a<r := Nat.lt_of_not_ge (fun h => no (secondAll D h))
  have nb : ¬Band g a b := fun k => no (second D k)
  obtain ⟨d,l,_,t⟩ := D.tail rfl nb
  have pos : 0<d := by
    by_cases e : d=0
    · rw [e,Nat.add_zero] at t
      have L : 2*(a+r)≤b := by
        by_cases k : b<2*(a+r)
        · rw [Nat.mod_eq_of_lt k] at t;omega
        omega
      exact False.elim (D.inert L (.inl ⟨rfl,t⟩))
    omega
  exact ⟨a,r,b,D,ra,nb,⟨d,pos,l,t⟩,fun _ h k => D.endX rfl h k,fun _ h k => D.guard h k⟩

theorem cutFive (D : Mixed11 S g a r b) (least : Least g p)
    (ub : ∀ s, S s → s≤M) (big : 3*M<p) : FiveLeft S g := by
  have pb := D.hb
  have no (q : Pure g (13*(b+1))) : False := by
    have := ub _ D.sv
    have := least.2 _ (asTail q)
    omega
  have ne : b+1≠a+r := fun t => no (by rw [t];exact D.aligned t)
  refine ⟨a,r,b,D,ne,?_,fun _ h k l => D.boundary h k l,?_⟩
  · intro h k t
    have := D.strip h k t
    omega
  intro ra
  exact ⟨fun m => no (D.congruent ra m),D.gapMod ra⟩

theorem fourOut (D : Plus S g a r b v) (least : Least g p)
    (ub : ∀ s, S s → s≤M) : p≤3*M := by
  have := ub _ D.su
  have := ub _ D.sv
  have pa := D.ha.1;have ab := D.hb
  rcases D.tag with e|e
  · subst v;have := least.2 _ (asTail (third D));omega
  subst v;have := least.2 _ (asTail (fourth D));omega

theorem ordLeft (F : Field S g) (ha : Nine S a) (no4 : ¬S 4) (wu : Wing u)
    (ps : Pieces S ten a u v) (bv : Back a v) (nv : ¬S 11)
    (late : v%13=11 → 13*a-2<v) (lead : Lead a u v)
    (least : Least g p) (ub : ∀ s, S s → s≤M) (big : 3*M<p)
    (no : ∀ i j, ¬Aligned8.rule S i j) : OneLeft S g ∨ TwoLeft S g := by
  let b := v/13+1
  let r := u/13
  have pa := ha.1
  have sv := (ps v).mpr (.inr (.inr (.inr rfl)))
  have su := (ps u).mpr (.inr (.inr (.inl rfl)))
  have ne : v≠11 := fun e => nv (e ▸ sv)
  have nine := ha.2.2 v sv
  unfold Back at bv
  have tag : v=13*b-4 ∨ v=13*b-2 := by unfold b;omega
  have ab : a<b := by unfold b;omega
  have n4 : u≠4 := fun h => no4 (h ▸ su)
  unfold Wing at wu
  have pr : 0<r := by unfold r;omega
  have split : u=13*r+2 ∨ u=13*r+4 := by unfold r;omega
  rcases split with h|h
  · rw [h] at ps lead
    have D : PlusTwo S g a r b v := ⟨F,ha,pr,ab,ps,tag,lead⟩
    rcases tag with k|k
    · rw [k] at D;exact .inl (cutOne D no)
    rw [k] at D;exact .inr (cutTwo D least ub big)
  rw [h] at ps
  exact False.elim (Nat.not_le_of_gt big (fourOut (a:=a) (b:=b) (r:=r)
    ⟨F,ha,pr,ab,ps,tag⟩ least ub))
end ZSix
