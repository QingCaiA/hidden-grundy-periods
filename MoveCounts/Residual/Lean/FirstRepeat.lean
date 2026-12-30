import FirstTail
namespace FirstMask.Long
open PureGame Delay Seven ZSix Residual
set_option maxHeartbeats 3600000
variable {S : Nat → Prop} {g : Nat → Nat} {a r b i : Nat}
variable (D : Long S g a r b)
include D

theorem flipLong (lt : i<b) : z g (i+(a+r)) ↔ ¬z g i := by
  have l := D.big;have ar := D.ar
  by_cases t : i+(a+r)<b
  · exact D.flip t
  let j := i+(a+r)-b
  have j0 : j<a+r := by unfold j;omega
  have f := D.copy j0
  rw [show b-(a+r)+j=i by unfold j;omega] at f
  rw [show i+(a+r)=b+j by unfold j;omega,f.1]
  by_cases jr : j<r
  · exact D.overZ jr
  have u := D.block (i:=j) (by omega) j0
  rw [ite_eq_right jr] at u
  have v := (D.mirror (i:=j-r) (by omega)).2
  rw [show b+r+(j-r)=b+j by omega] at v
  have pr := D.earlyWord (i:=j-r) (by omega)
  rw [start (show j-r<a by omega)] at pr
  rw [v]
  unfold y z
  omega

theorem repeatYZ (i : Nat) :
    (y g (i+(b+a+2*r)) ↔ y g i) ∧ (z g (i+(b+a+2*r)) ↔ z g i) := by
  have l := D.big;have pa := D.ha.1;have ar := D.ar
  let q := b+a+2*r
  induction i using Nat.strongRecOn with
  | ind i ih =>
    have h (j) (hj : j<i) : z g (j+q) ↔ z g j := (ih j hj).2
    have e := D.rect (i:=i+q) (by unfold q;omega)
    rw [show i+q-b-r=i+(a+r) by unfold q;omega,
      show i+q-b=i+r+(a+r) by unfold q;omega] at e
    have y0 : y g (i+q) ↔ y g i := by
      by_cases lb : i<b
      · have m : z g (i+q-a) ↔ ¬x g i := by
          by_cases a0 : a≤i
          · rw [show i+q-a=i-a+q by unfold q;omega,h _ (by omega)]
            exact D.stepA a0 lb
          rw [show i+q-a=b+r+(i+r) by unfold q;omega,(D.mirror (by omega : i+r<a+r)).2,
            D.front (by omega : i+r<b),D.stepR (by omega)]
          have h0 : X g i=3 := (before D.toBoard D.ha (i:=i) (by omega)).1
          unfold x
          omega
        have ok : z g (i+r+(a+r)) → z g (i+q-a-r) → y g i := by
          by_cases t : i+(a+r)<b
          · rw [D.flipLong (by omega : i+r<b),D.stepR (by omega)]
            by_cases s : i<a+r
            · rw [show i+q-a-r=b+r+i by unfold q;omega,(D.mirror s).2]
              exact fun _ h => h
            rw [show i+q-a-r=i-a-r+q by unfold q;omega,h _ (by omega),D.front lb]
            have k := D.flip (i:=i-a-r) (by omega)
            rw [show i-a-r+(a+r)=i by omega] at k
            grind only
          let j := i+(a+r)-b
          have jt : j<a+r := by unfold j;omega
          have u := (D.copy jt).2.2
          rw [show b-(a+r)+j=i by unfold j;omega] at u
          rw [show i+r+(a+r)=b+r+j by unfold j;omega,(D.mirror jt).2,u]
          exact fun e _ => e
        rw [e,m,D.flipLong lb]
        have v := D.front lb
        have w : b+r≤i+q := by unfold q;omega
        exact ⟨fun f => f.elim (fun s => v.mpr ⟨s.1,s.2.2⟩) (fun s => ok s.1 s.2),
          fun f => .inl ⟨(v.mp f).1,w,(v.mp f).2⟩⟩
      have m := D.rect (i:=i) (by omega)
      rw [show i+q-a=i-a+q by unfold q;omega,h _ (by omega),
          show i+r+(a+r)=i-b+q by unfold q;omega,h _ (by omega),
          show i-a+q-r=i-a-r+q by unfold q;omega,h _ (by omega)] at e
      by_cases u : b+r≤i
      · rw [show i+(a+r)=i-b-r+q by unfold q;omega,h _ (by omega)] at e
        rw [m,e]
        simp [u,show b+r≤i+q by unfold q;omega]
      let j := i-b
      have jr : j<r := by unfold j;omega
      have c : z g (i+(a+r)) → z g (i-b) := by
        rw [show i+(a+r)=b+r+(j+a) by unfold j;omega,(D.mirror (by omega : j+a<a+r)).2]
        intro v
        have k := (D.stepA (i:=j+a) (by omega) (by omega)).mpr ((D.front (by omega : j+a<b)).mp v).1
        rwa [Nat.add_sub_cancel] at k
      have a1 := D.overY (by omega : j<a+r)
      rw [show b+j=i by unfold j;omega] at a1
      change y g i ↔ z g (i-b) at a1
      exact ⟨fun f => a1.mpr ((e.mp f).elim (fun k => c k.2.2) And.left),
        fun f => e.mpr (.inr ((m.mp f).resolve_left fun k => u k.2.1))⟩
    refine ⟨y0,?_⟩
    change z g (i+q) ↔ z g i
    rw [D.chain (by unfold q;omega),y0]
    by_cases ir : r≤i
    · rw [show i+q-r=i-r+(b+a+2*r) by unfold q;omega,(ih (i-r) (by omega)).1,
        D.chain ir]
    rw [show i+q-r=b+r+(i+a) by unfold q;omega,(D.mirror (by omega : i+a<a+r)).1]
    have t := D.stepA (i:=i+a) (by omega) (by omega)
    rw [Nat.add_sub_cancel] at t
    have v := D.baseZ i
    unfold y z x at *
    omega
end FirstMask.Long
