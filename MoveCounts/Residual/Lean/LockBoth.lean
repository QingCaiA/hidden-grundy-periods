import Coherent
import Schedule6
namespace ZSix
open PureGame PureGame.Rigidity Delay Seven Oct
set_option maxHeartbeats 2200000
variable {S : Nat → Prop} {g : Nat → Nat} {a b r v i j d : Nat}

theorem gapEx {b : Nat} (hb : 0<b) (e : 13*b-2=13*b-4) : False := by omega
theorem lowEq {x y u : Nat} (x0 : 3≤x) (y0 : y=3 ∨ y=4) (op : u+y=7)
    (ne : u≠x) (le : ¬y<x) : x=y := by omega
theorem neAdd {x y : Nat} (op : x+y=7) : x≠y := by omega
theorem twoLow {x y : Nat} (h : x=3 ∨ x=4) (l : 3≤y) (lt : y<x) : y=3 := by omega
theorem beforeR {i r T : Nat} (pt : 0<T) (rt : r<T) (u : r≤i%T) (lr : r≤i) :
    (i-r)%T=i%T-r := by
  have := Schedule.step rt i
  have := Nat.mod_lt (i-r) pt
  omega
namespace PlusTwo
variable (D : PlusTwo S g a r b v)
include D

theorem inert (l : 2*(a+r)≤b)
    (fit : (v=13*b-2 ∧ b%(2*(a+r))=0) ∨ (v=13*b-4 ∧ b%(2*(a+r))=a)) :
    False := by
  let T := 2*(a+r)
  have pa := D.ha.1;have pr := D.hr;have ab := D.hb
  have pt : 0<T := by unfold T;omega
  have at' : a<T := by unfold T;omega
  have rt : r<T := by unfold T;omega
  have reg (i) : X g i=X g (i%T) ∧ Z g i=Z g (i%T) ∧ (Y g i=3 ↔ Y g (i%T)=3) := by
    induction i using Nat.strongRecOn with
    | ind i ih =>
      by_cases li : i<T
      · rw [Nat.mod_eq_of_lt li];simp
      let j := i%T
      have jl : j<T := Nat.mod_lt _ pt
      have jb : j<b := Nat.lt_of_lt_of_le jl l
      have capx := D.xcap jb
      have capz := D.zcap jb
      have qa := ih (i-a) (by omega)
      have qr := ih (i-r) (by omega)
      have za : Z g (i-a)+X g j=7 := by
        rw [qa.2.1]
        exact D.loopA l jl (Nat.mod_lt _ pt) ((Schedule.step at' i).resolve_left (by omega))
      have xr : X g (i-r)=Z g j := by
        rw [qr.1]
        exact D.loopR l jl (Nat.mod_lt _ pt) ((Schedule.step rt i).resolve_left (by omega))
      have extra (li' : b≤i) :
          (v=13*b-2 ∧ X g (i-b)=X g j ∧ Z g (i-b)=Z g j) ∨
          (v=13*b-4 ∧ Z g (i-b)+X g j=7) := by
        have qb := ih (i-b) (by omega)
        have e := Schedule.move pt li'
        have m := Nat.mod_lt (i-b) pt
        rcases fit with ⟨h,z⟩|⟨h,z⟩
        · left
          change b%T=0 at z
          have eq : (i-b)%T=j := by unfold j at *;omega
          rw [eq] at qb
          exact ⟨h,qb.1,qb.2.1⟩
        right
        refine ⟨h,?_⟩
        rw [qb.2.1]
        change b%T=a at z
        rw [z] at e
        exact D.loopA l jl m e
      have la : a≤i := Nat.le_trans (Nat.le_of_lt at') (Nat.le_of_not_gt li)
      have lr : r≤i := Nat.le_trans (Nat.le_of_lt rt) (Nat.le_of_not_gt li)
      have va := D.nine D.ha (Nat.sub_add_cancel la)
      have vr := D.right D.su (Nat.sub_add_cancel lr)
      have t := D.line i
      have pb : 0<b := Nat.lt_trans pa ab
      have ex9 (e : v=13*b-4) (k : b≤i) : Z g (i-b)+X g j=7 := by
        rcases extra k with h|h
        · exact False.elim (gapEx pb (h.1.symm.trans e))
        exact h.2
      have ex11 (e : v=13*b-2) (k : b≤i) : X g (i-b)=X g j ∧ Z g (i-b)=Z g j := by
        rcases extra k with h|h
        · exact h.2
        exact False.elim (gapEx pb (e.symm.trans h.1))
      clear fit extra qa
      have lowX := (D.line j).1
      have lowZ := (D.line j).2.2.1
      have x : X g i=X g j := by
        by_cases gt : X g j<X g i
        · rcases D.getX (i:=i) (k:=X g j) lowX gt with u|⟨e,k,u⟩|⟨e,k,u⟩
          · exact False.elim (neAdd za u.2)
          · exact False.elim (neAdd (ex9 e k) u)
          exact False.elim ((D.line (i-b)).2.2.2.2.1 ((ex11 e k).1.trans u.symm))
        exact lowEq t.1 capx za va.1 gt
      have y : Y g i=3 ↔ Y g j=3 := by
        rw [D.parityY jb]
        constructor
        · intro h
          exact ⟨capx.resolve_left (fun u => t.2.2.2.2.1 (x.trans (u.trans h.symm))),
            capz.resolve_left (fun u => vr.1 (xr.trans (u.trans h.symm)))⟩
        rintro ⟨x4,z4⟩
        by_cases h : Y g i=3
        · exact h
        have zaa : Z g (i-a)=3 := Nat.add_right_cancel (za.trans (by rw [x4]))
        have lt := Nat.lt_of_le_of_ne t.2.1 (Ne.symm h)
        rcases D.getY (i:=i) (Nat.le_refl 3) lt with u|u|u|⟨e,k,u⟩|⟨e,k,u⟩
        · exact False.elim ((show (3:Nat)≠4 by decide) (u.symm.trans (x.trans x4)))
        · exact False.elim ((D.line (i-a)).2.2.2.2.2.2 (zaa.trans u.2.symm))
        · exact False.elim ((show (3:Nat)≠4 by decide) (u.2.symm.trans (xr.trans z4)))
        · have k' : Z g (i-b)=3 := Nat.add_right_cancel ((ex9 e k).trans (by rw [x4]))
          exact False.elim ((D.line (i-b)).2.2.2.2.2.2 (k'.trans u.symm))
        exact False.elim ((show (3:Nat)≠4 by decide) (u.symm.trans ((ex11 e k).2.trans z4)))
      have z : Z g i=Z g j := by
        by_cases gt : Z g j<Z g i
        · rcases D.getZ (i:=i) (k:=Z g j) lowZ gt with u|u|⟨e,k,u⟩
          · exact False.elim (vr.1 (xr.trans u.symm))
          · exact False.elim ((D.line (i-r)).2.2.2.2.1 (xr.trans u.2.symm))
          exact False.elim ((D.line (i-b)).2.2.2.2.2.2 ((ex11 e k).2.trans u.symm))
        by_cases lt : Z g i<Z g j
        · have zi : Z g i=3 := twoLow capz t.2.2.1 lt
          have h := D.getZ (i:=j) (Nat.le_refl 3) (Nat.lt_of_le_of_lt t.2.2.1 lt)
          rcases h with u|⟨u,w⟩|h
          · exact False.elim (t.2.2.2.2.2.1 ((y.mpr u).trans zi.symm))
          · have eq : (i-r)%T=j-r := beforeR pt rt u lr
            rw [eq] at qr
            exact False.elim (vr.2.1 ((qr.2.2.mpr w).trans zi.symm))
          exact False.elim (Nat.not_le_of_lt jb h.2.1)
        exact Nat.le_antisymm (Nat.le_of_not_gt gt) (Nat.le_of_not_gt lt)
      exact ⟨x,z,y⟩
  obtain ⟨i,h⟩ := D.mustBreak
  have z := (reg i).2.1
  have := D.zcap (i:=i%T) (Nat.lt_of_lt_of_le (Nat.mod_lt _ pt) l)
  omega
end PlusTwo
end ZSix
