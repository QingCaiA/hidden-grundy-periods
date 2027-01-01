import Echo
namespace Dly
open PureGame Delay Seven ZSix
set_option maxHeartbeats 2000000
variable {S : Nat → Prop} {g : Nat → Nat} {a r b k : Nat}

def fixed (a r m : Nat) :=
  m∈eleven ∨ m=13*a-4 ∨ m=13*r+4
theorem splitTable (D : Game S g a r b) (m : Nat) :
    S m ↔ Extend (fixed a r) (13*b+2) m := by
  rw [D.tab];simp [Extend,fixed,or_assoc]

theorem existsGame (pa : 0<a) (pr : 0<r) (pb : 0<b) :
    ∃ g, Game (mem (steps a r b)) g a r b := by
  obtain ⟨_,_,p,m⟩ := legal pa pr pb
  obtain ⟨g,w⟩ := Aligned8.sg_exists p
  exact ⟨g,pa,pr,pb,m,w⟩

theorem pumping (D : Game S g a r b) (hr : 2≤r) (ra : r<a) (h : 2≤k)
    (e : b=k*(a+r+1)+1) :
    Flat g 13 (13*(a+r+1)) (13*b+2) ∧ Pure g (13*(a+r+b+1)) := by
  induction k using Nat.strongRecOn generalizing b g S with
  | ind k ih =>
    by_cases f : k=2
    · subst k;exact ⟨seed D hr ra e,westTwo D hr ra e⟩
    let j := a+r+1
    let l := (k-1)*j+1
    have big : 2*j+1≤l := Nat.add_le_add_right (Nat.mul_le_mul_right j (by omega)) _
    have eq : b=l+j := by
      have p := Nat.add_mul (k-1) 1 j
      rw [Nat.sub_add_cancel (by omega : 1≤k),Nat.one_mul] at p
      unfold l j at *;omega
    obtain ⟨f0,G⟩ := existsGame D.pa D.pr (show 0<l by omega)
    obtain ⟨flat,pu⟩ := ih (k-1) (by omega) G (by omega) rfl
    let d := 13*j
    let s := 13*l+2
    let t := d-2
    have fixedBound (m) (m0 : fixed a r m) : m≤d := by
      simp [fixed,eleven] at m0;unfold d j;omega
    have later (m) : S m ↔ Extend (fixed a r) (s+d) m := by
      rw [show s+d=13*b+2 by unfold d s;omega];exact splitTable D m
    have now : s+t=13*(a+r+l+1) := by unfold s t d j;omega
    have future : s+d+t=13*(a+r+b+1) := by unfold s t d j at *;omega
    rw [←now] at pu
    have res := insertBlock G.pos D.pos G.sg D.sg (splitTable G) later fixedBound
      (t:=13) (e:=t) (by unfold d;omega) (by unfold t d j;omega)
      (by unfold t d;omega) flat pu
    change Flat g 13 d (s+d) ∧ Pure g (s+d+t) ∧ _ at res
    rw [future,show s+d=13*b+2 by unfold d s;omega] at res
    exact ⟨res.1,res.2.1⟩

theorem west (D : Game S g a r b) (hr : 2≤r) (ra : r<a) (large : 1<b)
    (m : b%(a+r+1)=1) : Pure g (13*(a+r+b+1)) := by
  let k := b/(a+r+1)
  have e : b=k*(a+r+1)+1 := by
    have z := Nat.mod_add_div b (a+r+1)
    rw [m,Nat.mul_comm] at z
    unfold k;omega
  by_cases l : 2≤k
  · exact (pumping D hr ra l e).2
  rcases (show ∀ n : Nat, ¬2≤n → n=0 ∨ n=1 by omega) k l with f|f
  · rw [f,Nat.zero_mul] at e;omega
  rw [f,Nat.one_mul] at e
  exact westOne D hr ra (by omega)

/-- Disjoint from the old aligned short case. -/
def Long (a r b : Nat) :=
  (2≤a ∧ r=a ∧ b=1) ∨
  (2≤r ∧ r<a ∧ 1<b ∧ b%(a+r+1)=1) ∨
  (2≤a ∧ a<r ∧ b=2*r+2) ∨ (3≤a ∧ a<r ∧ b=2*r+3)

theorem exactLong (D : Game S g a r b) (m : Long a r b) :
    Pure g (13*(a+r+b+1)) ∧ Spec g (13*(a+r+b+1)) 0 := by
  have pair : b+1≠a+r ∧ Pure g (13*(a+r+b+1)) := by
    rcases m with ⟨h,t,u⟩|⟨h,t,u,l⟩|⟨h,t,u⟩|⟨h,t,u⟩
    · exact ⟨by omega,equalCase D h t u⟩
    · have big : a+r+1≤b := by
        by_cases e : b<a+r+1
        · rw [Nat.mod_eq_of_lt e] at l;omega
        omega
      exact ⟨by omega,west D h t u l⟩
    · exact ⟨by omega,east2 D h t u⟩
    exact ⟨by omega,east3 D h t u⟩
  exact ⟨pair.2,FifthMask.longSpec (D.mixed pair.2) pair.1 pair.2⟩

theorem family (pa : 0<a) (pr : 0<r) (pb : 0<b) (m : Long a r b) :
    let L := steps a r b
    L.Nodup ∧ L.length=8 ∧ Positive (mem L) ∧
    ∃ g, IsSG (mem L) g ∧ (fun n => g n=0)=PureExp.profile ∧
      Pure (fun n => g n=0) 13 ∧ Least (fun n => g n=0) 13 ∧
      Pure g (13*(a+r+b+1)) ∧ Spec g (13*(a+r+b+1)) 0 := by
  obtain ⟨nd,len,pos,_⟩ := legal pa pr pb
  obtain ⟨g,D⟩ := existsGame pa pr pb
  have h := Aligned8.outcome D.losses
  exact ⟨nd,len,pos,g,D.sg,funext (fun n => propext (D.losses n)),h.1,h.2,exactLong D m⟩
end Dly
