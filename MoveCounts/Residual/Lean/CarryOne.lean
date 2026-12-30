import LastStrip
import Charts
namespace ZSix
open PureGame PureGame.Rigidity Delay Seven Oct
set_option maxHeartbeats 2200000
variable {S : Nat → Prop} {g : Nat → Nat} {a b r v i j d : Nat}

namespace PlusTwo
variable (D : PlusTwo S g a r b (13*b-4))
include D

theorem seamB (ra : r≤a) (hi : i<b) :
    (X g i=3 → Z g (i+(a+2*r))≠3) ∧ (Y g i=3 → W g (i+(a+2*r))≠3) := by
  have pa := D.ha.1;have pr := D.hr
  have p := D.baseProfile ra hi
  unfold Stripe.x Stripe.y at p
  have mi := Nat.mod_lt i (show 0<2*(a+r) by omega)
  have m := Short.walk (show i+(a+2*r)=i+(a+2*r) from rfl) (show a+2*r<2*(a+r) by omega)
  have ui := Nat.mod_lt (i+(a+2*r)) (show 0<2*(a+r) by omega)
  by_cases l : i+(a+2*r)<b
  · have t := D.baseProfile ra l
    unfold Stripe.z Stripe.w at t
    omega
  let d := i+(a+2*r)-b
  have e : b+d=i+(a+2*r) := by unfold d;omega
  have dt : d<a+2*r := by omega
  have t := D.stage ra d dt
  rw [e] at t
  have w := Short.walk e (show d<2*(a+r) by omega)
  have l' := Nat.mod_lt (i+(a+2*r)) (show 0<2*(a+r) by omega)
  have q := D.place ra
  unfold widthLast at t
  omega

theorem seamA (ra : r≤a) (hi : i<a) :
    (X g i=3 → Z g (i+(b+2*r))≠3) ∧ (Y g i=3 → W g (i+(b+2*r))≠3) := by
  have t := D.stage ra (i+2*r) (by omega)
  rw [show b+(i+2*r)=i+(b+2*r) by omega] at t
  have u : Y g i=4 := (before D.toBoard D.ha hi).2.1
  unfold widthLast at t
  have := D.hr
  omega

theorem seamR (ra : r≤a) (hi : i<r) :
    (Y g i=3 → X g (i+(b+a+r))≠3) ∧ (Z g i=3 → Y g (i+(b+a+r))≠3) ∧
    (W g i=3 → Z g (i+(b+a+r))≠3) := by
  have t := D.stage ra (a+r+i) (by omega)
  rw [show b+(a+r+i)=i+(b+a+r) by omega] at t
  have f := D.earlyWord hi
  rw [start (by omega : i<a)] at f
  omega

theorem carry (ra : r≤a) (i) :
    (X g (i+(b+a+2*r))=3 ↔ X g i=3) ∧ (Y g (i+(b+a+2*r))=3 ↔ Y g i=3) ∧
    (Z g (i+(b+a+2*r))=3 ↔ Z g i=3) ∧ (W g (i+(b+a+2*r))=3 ↔ W g i=3) := by
  have pa := D.ha.1;have pr := D.hr;have ab := D.hb
  induction i using Nat.strongRecOn with
  | ind i ih =>
    let P := b+a+2*r
    have transport (d : Nat) (f : Nat → Nat) (h : Prop) (_pd : 0<d) (bd : d≤P)
        (prev : d≤i → (f (i-d+P)=3 ↔ f (i-d)=3))
        (init : i<d → h → f (i+P-d)≠3) :
        ((d≤i ∧ f (i-d)=3) → d≤i+P ∧ f (i+P-d)=3) ∧
        (h → ¬(d≤i ∧ f (i-d)=3) → ¬(d≤i+P ∧ f (i+P-d)=3)) := by
      by_cases l : d≤i
      · rw [show i+P-d=i-d+P by omega,prev l]
        exact ⟨fun x => ⟨by omega,x.2⟩,fun _ u v => u ⟨l,v.2⟩⟩
      exact ⟨fun x => False.elim (l x.1),fun k _ v => init (by omega) k v.2⟩
    have sXZa := transport a (Z g) (X g i=3) (by omega) (by unfold P;omega)
      (fun _ => (ih (i-a) (by omega)).2.2.1) (by
        intro l
        rw [show i+P-a=i+(b+2*r) by unfold P;omega]
        exact (D.seamA ra l).1)
    have sXZb := transport b (Z g) (X g i=3) (by omega) (by unfold P;omega)
      (fun _ => (ih (i-b) (by omega)).2.2.1) (by
        intro l
        rw [show i+P-b=i+(a+2*r) by unfold P;omega]
        exact (D.seamB ra l).1)
    have hX : X g (i+P)=3 ↔ X g i=3 := by
      constructor
      · intro e
        apply (D.baseX i).mpr
        intro u
        apply (D.baseX (i+P)).mp e
        exact (Or.imp sXZa.1 sXZb.1) u
      intro e
      have u := (D.baseX i).mp e
      apply (D.baseX (i+P)).mpr
      rintro (t|t)
      · exact sXZa.2 e (fun p => u (.inl p)) t
      exact sXZb.2 e (fun p => u (.inr p)) t
    have sYWa := transport a (W g) (Y g i=3) (by omega) (by unfold P;omega)
      (fun _ => (ih (i-a) (by omega)).2.2.2) (by
        intro l
        rw [show i+P-a=i+(b+2*r) by unfold P;omega]
        exact (D.seamA ra l).2)
    have sYXr := transport r (X g) (Y g i=3) (by omega) (by unfold P;omega)
      (fun _ => (ih (i-r) (by omega)).1) (by
        intro l
        rw [show i+P-r=i+(b+a+r) by unfold P;omega]
        exact (D.seamR ra l).1)
    have sYWb := transport b (W g) (Y g i=3) (by omega) (by unfold P;omega)
      (fun _ => (ih (i-b) (by omega)).2.2.2) (by
        intro l
        rw [show i+P-b=i+(a+2*r) by unfold P;omega]
        exact (D.seamB ra l).2)
    have hY : Y g (i+P)=3 ↔ Y g i=3 := by
      constructor
      · intro e
        apply (D.baseY i).mpr
        intro u
        apply (D.baseY (i+P)).mp e
        exact (Or.imp hX.mpr (Or.imp sYWa.1 (Or.imp sYXr.1 sYWb.1))) u
      intro e
      have u := (D.baseY i).mp e
      apply (D.baseY (i+P)).mpr
      rintro (t|t|t|t)
      · exact u (.inl (hX.mp t))
      · exact sYWa.2 e (fun p => u (.inr (.inl p))) t
      · exact sYXr.2 e (fun p => u (.inr (.inr (.inl p)))) t
      exact sYWb.2 e (fun p => u (.inr (.inr (.inr p)))) t
    have sZYr := transport r (Y g) (Z g i=3) (by omega) (by unfold P;omega)
      (fun _ => (ih (i-r) (by omega)).2.1) (by
        intro l
        rw [show i+P-r=i+(b+a+r) by unfold P;omega]
        exact (D.seamR ra l).2.1)
    have hZ : Z g (i+P)=3 ↔ Z g i=3 := by
      constructor
      · intro e
        apply (D.baseZ i).mpr
        intro u
        apply (D.baseZ (i+P)).mp e
        exact (Or.imp hY.mpr sZYr.1) u
      intro e
      have u := (D.baseZ i).mp e
      apply (D.baseZ (i+P)).mpr
      rintro (t|t)
      · exact u (.inl (hY.mp t))
      exact sZYr.2 e (fun p => u (.inr p)) t
    have sWZr := transport r (Z g) (W g i=3) (by omega) (by unfold P;omega)
      (fun _ => (ih (i-r) (by omega)).2.2.1) (by
        intro l
        rw [show i+P-r=i+(b+a+r) by unfold P;omega]
        exact (D.seamR ra l).2.2)
    have hW : W g (i+P)=3 ↔ W g i=3 := by
      constructor
      · intro e
        apply (D.baseW i).mpr
        intro u
        apply (D.baseW (i+P)).mp e
        exact (Or.imp hZ.mpr sWZr.1) u
      intro e
      have u := (D.baseW i).mp e
      apply (D.baseW (i+P)).mpr
      rintro (t|t)
      · exact u (.inl (hZ.mp t))
      exact sWZr.2 e (fun p => u (.inr p)) t
    exact ⟨hX,hY,hZ,hW⟩
end PlusTwo
end ZSix
