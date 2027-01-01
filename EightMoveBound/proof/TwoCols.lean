import OneWall

namespace Ninth
open PureGame PureGame.Rigidity Delay Oct
set_option maxHeartbeats 1700000

def Xcol (i : Nat) := i%13=5
def Zcol (i : Nat) := i%13=12
def BackLag (S : Nat → Prop) (a : Nat) := 0<a ∧ S (13*a-6)
def FrontLag (S : Nat → Prop) (d : Nat) := S (13*d+6)

structure FourData (S : Nat → Prop) (g : Nat → Nat) : Prop where
  pos : Positive S
  sg : IsSG S g
  pr : Prefix S choice4
  safe : Avoids S [0,1,3,4,9,10,12]
  pure : ∃ p, Pure g p

namespace FourData
variable {S : Nat → Prop} {g : Nat → Nat} {a d i p q M : Nat}
variable (D : FourData S g)
include D

theorem word : Word block4 g 13 := word_of_prefix D.pos D.sg D.pr verify4

theorem static : Static g := by
  intro n x y
  have b := base4 D.pr D.safe
  have h := palette (by decide) D.pos D.sg D.word b.1 b.2 test4 n
  simp [P4,x,y] at h
  have l : ∀ r : Fin 13, get block4 r.val<4 := by decide +kernel
  have t : get block4 (n%13)<4 := l ⟨_,by omega⟩
  omega

theorem shores (m : q%13=0) : Shores S g q Xcol Zcol := by
  refine ⟨D.pos,D.sg,D.pure,?_,?_,?_,?_,?_⟩
  · intro i ne
    unfold Xcol Zcol
    by_cases t : i%13=5 ∨ i%13=12
    · exact t
    rw [D.static i (by omega) (by omega),D.static (i+q) (by omega) (by omega),
      show (i+q)%13=i%13 by omega] at ne
    contradiction
  · intro i;unfold Xcol;omega
  · intro i;unfold Zcol;omega
  · intro i s sm x l
    have := D.safe s sm
    simp only [List.mem_cons,List.not_mem_nil] at this
    unfold Xcol Zcol at *
    omega
  intro i s sm x l
  have := D.safe s sm
  simp only [List.mem_cons,List.not_mem_nil] at this
  unfold Xcol Zcol at *
  omega

theorem eitherSide (m : q%13=0) (hq : 0<q) :
    (Pure g q ↔ Clear S g q Xcol Zcol) ∧ (Pure g q ↔ Clear S g q Zcol Xcol) :=
  ⟨(D.shores m).test hq,(D.shores m).flip.test hq⟩

theorem start : X g 0=2 := by
  change g 5=2
  rw [← D.word.2 5 (by decide)]
  rfl

/-- Every nonzero forward delay may have its own reflected back edge. -/
theorem seed (hq : 0<q)
    (mir : ∀ s, S s → s%13=6 → s≠6 → ∃ t, S t ∧ s+t=13*q) :
    Pure g (13*q) ↔ Z g q≠2 := by
  have m := (D.eitherSide (q:=13*q) (by omega) (by omega)).1
  have ini : g 5=2 := D.start
  rw [m]
  constructor
  · intro c
    have six : S 6 := (D.pr 6 (by decide)).mpr (by decide)
    have e := c 5 6 (by unfold Xcol;decide) six (by decide) (by omega) (by unfold Zcol;omega)
    rwa [ini,show 5+13*q-6=13*q-1 by omega] at e
  intro z i s x sm le ok r
  unfold Xcol at x
  unfold Zcol at r
  by_cases e : s=6
  · rw [show i=5 by omega,ini,show 5+13*q-s=13*q-1 by omega]
    exact z
  obtain ⟨t,st,f⟩ := mir s sm (by omega) e
  exact Ne.symm (along D.sg st (by omega))

theorem zRoute (hi : 0<i) (h : Z g i≠2) :
    ∃ a, BackLag S a ∧ a≤i ∧ X g (i-a)=2 := by
  have b := base4 D.pr D.safe
  have t := palette (by decide) D.pos D.sg D.word b.1 b.2 test4 (13*i-1)
  simp [P4,show (13*i-1)%13=12 by omega] at t
  unfold Z at h
  obtain ⟨s,sm,l,e⟩ := (D.sg (13*i-1)).2 2 (by omega)
  have r := D.safe _ sm
  simp only [List.mem_cons,List.not_mem_nil] at r
  have val : (13*i-1-s)%13=5 := by
    by_cases y : (13*i-1-s)%13=5
    · exact y
    rw [D.static _ y (by omega)] at e
    have fixed : ∀ j : Fin 13, get block4 j.val=2 → j.val=5 ∨ j.val=12 ∨ j.val=8 ∨ j.val=9 :=
      by decide +kernel
    have w := fixed ⟨_,by omega⟩ e
    change (13*i-1-s)%13=5 ∨ (13*i-1-s)%13=12 ∨ (13*i-1-s)%13=8 ∨ (13*i-1-s)%13=9 at w
    omega
  refine ⟨s/13+1,⟨by omega,by rwa [show 13*(s/13+1)-6=s by omega]⟩,by omega,?_⟩
  unfold X
  rwa [show 13*(i-(s/13+1))+5=13*i-1-s by omega]

theorem edge (fd : FrontLag S d) (hi : 0<i) (h : X g (i+d)=2) : Z g i≠2 := by
  unfold X at h
  unfold Z
  rw [←h]
  exact along D.sg fd (by omega)

theorem route (hi : 0<i) (h : X g i=2) :
    ∃ a, BackLag S a ∧ a≤i ∧ X g (i-a)=2 := by
  have f : FrontLag S 0 := (D.pr 6 (by decide)).mpr (by decide)
  exact D.zRoute hi (D.edge f hi h)

theorem after (d : Nat) : ∃ n, d<n ∧ X g n=2 ∧
    ∀ j, d<j → j<n → X g j≠2 := by
  obtain ⟨p,pu⟩ := D.pure
  have e : X g (p*(d+1))=2 := by
    unfold X
    rw [show 13*(p*(d+1))+5=5+p*((d+1)*13) by
      rw [Nat.mul_comm 13, Nat.mul_assoc];omega,
      times (show From g p 0 from fun n _ => pu.2 n) _ 5 (by omega)]
    exact D.start
  have exist : ∃ i, d<i ∧ X g i=2 :=
    ⟨_,Nat.le_mul_of_pos_left (d+1) pu.1,e⟩
  obtain ⟨i,hi,hit⟩ := exist
  clear e
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases u : ∃ j, d<j ∧ j<i ∧ X g j=2
    · obtain ⟨j,t,l,eq⟩ := u
      exact ih _ l t eq
    exact ⟨i,hi,hit,fun j t l eq => u ⟨j,t,l,eq⟩⟩

/-- A return beyond d with no reflected seed must use a composite offset. -/
theorem gap (fd : FrontLag S d) (single : ∀ r, FrontLag S r → r=0 ∨ r=d)
    (ub : ∀ s, S s → s≤M) (lp : Least g p) (big : 2*M<p) :
    (∀ u, BackLag S u → Z g (d+u)=2) ∧
    ∃ t u v w, ¬BackLag S t ∧ BackLag S u ∧ BackLag S v ∧ BackLag S w ∧
      v+w≤t ∧ t<u ∧ w≤d ∧ X g (d+t)=2 ∧ X g (d+t-u)=2 ∧ X g (t-v)=2 ∧
      (∀ j, d<j → j<d+t → X g j≠2) := by
  have no (a) (b : BackLag S a) : Z g (d+a)=2 := by
    have ha := b.1
    by_cases h : Z g (d+a)=2
    · exact h
    have t : Pure g (13*(d+a)) := by
      apply (D.seed (by omega) ?_).mpr h
      intro s m r e
      have m' : FrontLag S (s/13) := by unfold FrontLag;rwa [show 13*(s/13)+6=s by omega]
      have := single _ m'
      exact ⟨_,b.2,by omega⟩
    have := lp.2 _ (asTail t)
    have bd := ub _ b.2
    have ff := ub _ fd
    omega
  refine ⟨no,?_⟩
  obtain ⟨n,dn,e,first⟩ := D.after d
  obtain ⟨u,bu,un,xu⟩ := D.route (by omega) e
  have hu := bu.1
  have small : n-u≤d := by
    by_cases h : d<n-u
    · exact False.elim (first _ h (by omega) xu)
    omega
  have z := D.edge fd (i:=n-d) (by omega) (by rwa [Nat.sub_add_cancel (by omega : d≤n)])
  have bad : ¬BackLag S (n-d) := by
    intro b
    have ff : FrontLag S 0 := (D.pr 6 (by decide)).mpr (by decide)
    have y := D.edge ff (i:=n) (by omega) e
    exact y (by simpa [show d+(n-d)=n by omega] using no _ b)
  obtain ⟨v,bv,vn,xv⟩ := D.zRoute (by omega) z
  have vn' : v<n-d := by
    have : v≠n-d := fun f => bad (f ▸ bv)
    omega
  obtain ⟨w,bw,wn,_⟩ := D.route (by omega) xv
  have hv := bv.1
  have wle : w≤d := by
    by_cases z : d<n-d-v
    · exact False.elim (first _ z (by omega) xv)
    omega
  have ne : n-d≠u := fun h => bad (h.symm ▸ bu)
  refine ⟨n-d,u,v,w,bad,bu,bv,bw,by omega,by omega,wle,?_,?_,xv,?_⟩
  all_goals rw [show d+(n-d)=n by omega];assumption

theorem linear (fd : FrontLag S d) (single : ∀ r, FrontLag S r → r=0 ∨ r=d)
    (ub : ∀ s, S s → s≤M) (lp : Least g p)
    (range : (∀ a, BackLag S a → d<a) ∨
      (∀ a b, BackLag S a → BackLag S b → b≤2*a)) :
    p≤2*M := by
  apply Nat.le_of_not_gt
  intro big
  obtain ⟨_,_,u,v,w,_,bu,bv,bw,t,l,s,_⟩ := D.gap fd single ub lp big
  rcases range with h|h
  · have := h w bw;omega
  have := h v u bv bu
  have := h w u bw bu
  omega

end FourData
end Ninth
