import Gap

namespace Oct
open PureGame PureGame.Rigidity Delay Height13 Seven

def Single (S : Nat → Prop) (a : Nat) :=
  ∀ s, S s → (s%13=9 ∨ s%13=11) → s=13*a-4

theorem common {S g a} (B : Board S g) (ha : Nine S a) (one : Single S a)
    (no4 : ∀ s, S s → s%13≠4) (i : Nat) : g (13*i+10)≤4 := by
  have pos := ha.1
  have cap (k) : g (13*k+6)≤4 := by
    by_cases h : g (13*k+6)≤4
    · exact h
    have src (v) (hv : v=3 ∨ v=4) : g (13*k+6-(13*a-4))=v := by
      obtain ⟨j,c,s,ss,hc,e,f⟩ := B.reach (i:=k) (r:=6) (by decide)
        (show 3≤v by omega) (by omega)
      have safe := B.safe s ss
      simp only [List.mem_cons,List.not_mem_nil] at safe
      unfold Live at hc
      have := one s ss (by omega)
      rwa [show 13*k+6-(13*a-4)=13*j+c by omega]
    have := src 3 (by decide)
    have := src 4 (by decide)
    omega
  by_cases h : g (13*i+10)≤4
  · exact h
  have src (v) (hv : v=3 ∨ v=4) :
      ∃ j s, S s ∧ 13*j+8+s=13*i+10 ∧ g (13*j+8)=v := by
    obtain ⟨j,c,s,ss,hc,e,f⟩ := B.reach (i:=i) (r:=10) (by decide)
      (show 3≤v by omega) (by omega)
    have safe := B.safe s ss
    simp only [List.mem_cons,List.not_mem_nil] at safe
    have := no4 s ss
    have := one s ss
    unfold Live at hc
    have eq : c=8 := by omega
    subst c
    exact ⟨j,s,ss,e,f⟩
  obtain ⟨j,s,ss,e,v⟩ := src 3 (by decide)
  obtain ⟨k,t,st,f,w⟩ := src 4 (by decide)
  obtain ⟨p,hp⟩ := B.cycle
  have large := Nat.le_mul_of_pos_left i hp.1
  let l := j+k+p*i-i
  have l1 : g (13*l+6)≠3 := by
    have r : 13*l+6+t=13*j+8+13*(p*i) := by unfold l;omega
    have z := along B.mex st r
    rw [show 13*(p*i)=p*(13*i) by rw [←Nat.mul_assoc,Nat.mul_comm 13 p,Nat.mul_assoc],
      times (show From g p 0 from fun n _ => hp.2 n) _ _ (by omega),v] at z
    exact z
  have l2 : g (13*l+6)≠4 := by
    have r : 13*l+6+s=13*k+8+13*(p*i) := by unfold l;omega
    have z := along B.mex ss r
    rw [show 13*(p*i)=p*(13*i) by rw [←Nat.mul_assoc,Nat.mul_comm 13 p,Nat.mul_assoc],
      times (show From g p 0 from fun n _ => hp.2 n) _ _ (by omega),w] at z
    exact z
  have := cap l
  have := (B.high (13*l+6)).mpr (by unfold Live;omega)
  omega

def Plain (S : Nat → Prop) := ∀ s, S s → s%13=2 → s=2

theorem lockSide {S g a} (B : Board S g) (ha : Nine S a)
    (sub : ∀ x ∈ ten, S x) (side : Plain S ∨ Single S a)
    (no4 : ∀ s, S s → s%13≠4) : g=Flip.g a := by
  apply Classical.byContradiction
  intro ne
  obtain ⟨x,y,t,st,xy,nt,dt,eq,pre⟩ := first B ha sub ne
  obtain ⟨hr,hc⟩ := live_conflict (B.safe _ st) xy eq
  let i := x/13
  let r := x%13
  let j := y/13
  let c := y%13
  have xr : 13*i+r=x := Nat.div_add_mod x 13
  have yc : 13*j+c=y := Nat.div_add_mod y 13
  rw [← xr,← yc] at xy eq
  rw [← yc] at pre
  have il := early B ha.1 st hr hc xy eq pre
  have safe := B.safe t st
  simp only [List.mem_cons,List.not_mem_nil] at safe
  obtain ⟨ja,dir⟩ := direction hr hc xy il eq (by omega) (by omega) (by omega)
    (no4 t st) (ha.2.2 t st)
  have pos := ha.1
  have row (u) (hu : Live u) :
      g (13*(j-a)+u)=if u=6 ∨ u=10 then phase a (j-a) else 7-phase a (j-a) := by
    have lc : Live c := hc
    rw [pre _ (by unfold Live at hu lc;omega),read _ _ _ hu]
  let d := a-i
  let b := j-i
  have hd : 0<d := by unfold d;omega
  have le : d≤a := by unfold d;omega
  have hb : 0<b := by unfold b;omega
  have add : d+(j-a)=b := by unfold d b;omega
  have r6 := row 6 (by unfold Live;decide)
  have r8 := row 8 (by unfold Live;decide)
  have r10 := row 10 (by unfold Live;decide)
  have r12 := row 12 (by unfold Live;decide)
  change g (13*(j-a)+6)=phase a (j-a) at r6
  change g (13*(j-a)+8)=7-phase a (j-a) at r8
  change g (13*(j-a)+10)=phase a (j-a) at r10
  change g (13*(j-a)+12)=7-phase a (j-a) at r12
  rcases dir with ⟨u|u,z⟩|⟨u,z⟩
  · have step : t=13*b+2 := u
    rcases side with p|one
    · have := p t st (by omega)
      omega
    obtain ⟨k,h⟩ := B.wrap d
    have front := before B ha (i:=a-d) (by omega)
    have c3 : g (13*k+10) ≠ 3 := fun w =>
      h _ 10 (13*(a-d)+6) ha.2.1 (by omega) (w.trans front.1.symm)
    have c4 : g (13*k+10) ≠ 4 := fun w =>
      h _ 10 (13*(j-a)+12) st (by omega) (by omega)
    have := common B ha one no4 k
    have := (B.high (13*k+10)).mpr (by unfold Live;omega)
    omega
  · have step : t=13*b-2 := u
    have thin : Thin S := by
      rcases side with p|one
      · intro s v ss _ ns _ rs _
        have := p s ss
        have := no4 s ss
        omega
      have := one t st (by omega)
      omega
    exact forbidLeft B ha thin (b:=b) (by rwa [← step]) hb hd le add (by omega) (by omega)
  have step : t=13*b-4 := u
  have thin : Thin S := by
    rcases side with p|one
    · intro s v ss _ ns _ rs _
      have := p s ss
      have := no4 s ss
      omega
    have := one t st (by omega)
    omega
  exact forbidSecond B ha thin (b:=b) (by rwa [← step]) hd le add (by omega) (by omega)

end Oct
