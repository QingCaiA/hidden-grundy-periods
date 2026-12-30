import Front
namespace ZSix
open PureGame PureGame.Rigidity Delay Seven Oct
set_option maxHeartbeats 2200000
variable {S : Nat → Prop} {g : Nat → Nat} {a b r v i j d : Nat}

namespace PlusTwo
variable (D : PlusTwo S g a r b (13*b-4))
include D

theorem back (h : i+b=j) : Z g i≠X g j ∧ W g i≠Y g j := by
  have := D.hb
  exact ⟨along D.mex D.sv (by omega),along D.mex D.sv (by omega)⟩

theorem lowLow (i j : Nat) (e : i+a+r=j ∨ i+b+r=j) (y : Y g j=3) : Y g i≠3 := by
  have ne : W g (i+r)≠3 := by
    rcases e with h|h
    · exact fun t => (D.nine D.ha (i:=i+r) (j:=j) (by omega)).2 (t.trans y.symm)
    exact fun t => (D.back (i:=i+r) (j:=j) (by omega)).2 (t.trans y.symm)
  have := D.line (i+r)
  have h := D.getW (i:=i+r) (Nat.le_refl 3) (by omega)
  rw [Nat.add_sub_cancel] at h
  have := D.line i
  have := D.right D.su (i:=i) rfl
  omega

theorem pred (i j : Nat) (e : i+a=j ∨ i+b=j)
    (y : Y g j=3) : Z g i=3 ↔ Y g i≠3 := by
  refine ⟨fun z => by have := D.line i;omega,?_⟩
  intro ne
  by_cases u : Z g i=3
  · exact u
  have := D.line i
  rcases D.getZ (i:=i) (Nat.le_refl 3) (by omega) with h|⟨l,h⟩|h
  · omega
  · exact False.elim (D.lowLow (i-r) j (by omega) y h)
  have := D.hb
  omega

theorem push (i j : Nat) (e : i+b=j) (y : Y g (j+r)=4) (z : Z g i=3) :
    Y g (i+r)=3 := by
  have := D.line (i+r)
  have := D.line i
  have := D.back (i:=i+r) (j:=j+r) (by omega)
  have := D.right D.su (i:=i) rfl
  have w := D.getW (i:=i+r) (k:=4) (by decide)
  have u := D.getZ (i:=i+r) (Nat.le_refl 3)
  rw [Nat.add_sub_cancel] at w u
  have := D.hb
  omega

theorem tall (i) (_l : b≤i) (y : Y g i=3) (w : Y g (i+r)=4) :
    Z g (i-b)=3 ↔ Z g (i-a)≠3 := by
  have := D.hb
  have := D.line i
  have := D.right D.su (i:=i) rfl
  have := D.getX (i:=i) (Nat.le_refl 3)
  have := D.getX (i:=i) (k:=4) (by decide)
  omega

theorem ribbon (ra : r≤a) :
    ∃ n, 2*b+2*r<n ∧ ∀ d, 1≤d → d≤r →
      Y g (n-d)=4 ∧ Y g (n-d-r)=3 := by
  have ab := D.hb;have pr := D.hr
  obtain ⟨p,hp⟩ := D.cycle
  let n := p*(2*b+2*r+1)
  have ln : 2*b+2*r+1≤n := Nat.le_mul_of_pos_left _ hp.1
  have cp (i c) : g (13*(n+i)+c)=g (13*i+c) := by
    unfold n
    rw [Nat.mul_add,←Nat.mul_assoc,Nat.mul_comm 13 p,Nat.mul_assoc,Nat.add_assoc,Nat.add_comm]
    exact times (show From g p 0 from fun i _ => hp.2 i) _ _ (by omega)
  refine ⟨n,ln,?_⟩
  intro d lo hi
  have z := (D.nine D.ha (i:=n-d) (j:=n+(a-d)) (by omega)).1
  have t := D.right D.su (i:=n-d) (j:=n+(r-d)) (by omega)
  obtain ⟨_,y,w⟩ := t
  unfold X at z;unfold Z at y;unfold W at w
  rw [cp] at z y w
  have f := D.earlyWord (i:=r-d) (by omega)
  rw [start (by omega : r-d<a)] at f
  have zn : Z g (n-d)≠3 := fun h => z (h.trans (before D.toBoard D.ha (i:=a-d) (by omega)).1.symm)
  have zf : Z g (n-d)≠4 := fun h => w (h.trans f.2.2.2.symm)
  have yn : Y g (n-d)≠3 := fun h => y (h.trans f.2.2.1.symm)
  have := D.line (n-d)
  have := D.getZ (i:=n-d) (Nat.le_refl 3) (by omega)
  have := D.getZ (i:=n-d) (k:=4) (by decide) (by omega)
  omega

theorem width (ra : r≤a) (le : b-a≤r) :
    ∃ P : Nat → Prop, (∀ d, 1≤d → d+(b-a)≤r → (P d ↔ ¬P (d+(b-a)))) ∧
      (∀ d, 1≤d → d≤b-a → P d) ∧ (∀ d, d≤r → r<d+(b-a) → P d) := by
  obtain ⟨n,ln,h⟩ := D.ribbon ra
  have ab := D.hb
  let P := fun d => Z g (n-d-r-b)=3
  have rim (d) (hi : d≤r) (lo : r<d+(b-a)) : P d ∧ P (d+(b-a)-r) := by
    let i := n-d-r
    let j := d+(b-a)-r
    have t := h d (by omega) hi
    have u := h j (by unfold j;omega) (by unfold j;omega)
    have l : Y g i=3 := t.2
    have m : Y g (i+r)=4 := by rw [show i+r=n-d by unfold i;omega];exact t.1
    have ne := D.lowLow (i-b) (n-j-r) (.inl (by unfold i j;omega)) u.2
    have s := (D.pred (i-b) i (.inr (by unfold i;omega)) l).mpr ne
    have prev := D.push (i-b) i (by unfold i;omega) m s
    have next := D.tall (n-j-r) (by unfold j;omega) u.2
      (by rw [Nat.sub_add_cancel (by unfold j;omega)];exact u.1)
    rw [show i-b+r=n-j-r-a by unfold i j;omega] at prev
    exact ⟨s,next.mpr (fun q => (D.line _).2.2.2.2.2.1 (prev.trans q.symm))⟩
  refine ⟨P,?_,?_,fun d hi lo => (rim d hi lo).1⟩
  · intro d lo hi
    have t := h (d+(b-a)) (by omega) hi
    have e := D.tall (n-(d+(b-a))-r) (by omega) t.2 (by rw [Nat.sub_add_cancel (by omega)];exact t.1)
    unfold P
    rw [show n-d-r-b=n-(d+(b-a))-r-a by omega]
    exact ⟨fun k l => e.mp l k,fun k => Classical.byContradiction fun l => k (e.mpr l)⟩
  intro d lo hi
  have t := (rim (r+d-(b-a)) (by omega) (by omega)).2
  rwa [show r+d-(b-a)+(b-a)-r=d by omega] at t
end PlusTwo
end ZSix
