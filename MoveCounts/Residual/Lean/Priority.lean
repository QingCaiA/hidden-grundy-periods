import Wings
namespace Oct
open PureGame PureGame.Rigidity Delay Height13 Seven

def Lead (a u v : Nat) :=
  ¬Fits a u ∧ ∃ i, i<a ∧ (u%13=2 → phase a (i+u/13)=4) ∧ (u%13=4 → phase a (i+u/13)=3) ∧
    (∀ j, j<a → (v%13=9 → phase a (j+(v/13+1))=3 → i+u/13<j+(v/13+1)) ∧
      (v%13=11 → phase a (j+(v/13+1))=4 → i+u/13<j+(v/13+1)))

theorem lead {S g a U V} (B : Board S g) (ha : Nine S a)
    (sub : ∀ x ∈ ten, S x) (thin : Thin S) (ps : Pieces S ten a U V)
    (wu : Wing U) (bv : Back a V) (ne : g≠Flip.g a) : Lead a U V := by
  obtain ⟨x,y,t,st,xy,nt,dt,eq,pre⟩ := first B ha sub ne
  have bad : ¬Fits a t := fun f =>
    cleanAll ha.1 ((arithmetic ha.1 (B.safe t st)).mpr f) x (by rwa [xy])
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
  have pos := ha.1
  have good : t=U := by
    by_cases h : t=U
    · exact h
    have m : t=V := by
      rcases (ps t).mp st with e|e|e|e
      · contradiction
      · contradiction
      · contradiction
      exact e
    unfold Back at bv
    obtain ⟨ja,dir⟩ := direction hr hc xy il eq (by omega) (by omega) (by omega)
      (by omega) (ha.2.2 t st)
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
    · omega
    · have step : t=13*b-2 := u
      exact False.elim (forbidLeft B ha thin (b:=b) (by rwa [← step])
        hb hd le add (by omega) (by omega))
    have step : t=13*b-4 := u
    exact False.elim (forbidSecond B ha thin (b:=b) (by rwa [← step]) hd le add (by omega) (by omega))
  subst t
  have sv := (ps V).mpr (.inr (.inr (.inr rfl)))
  unfold Wing at wu
  unfold Live at hr hc
  have jj : j=i+U/13 ∧ c>6 := by omega
  refine ⟨bad,i,il,?_,?_,?_⟩
  · intro m
    rw [←jj.1]
    rw [read _ _ _ hr,read _ _ _ hc,start il] at eq
    have := bits a j
    split at eq <;> split at eq <;> omega
  · intro m
    rw [←jj.1]
    rw [read _ _ _ hr,read _ _ _ hc,start il] at eq
    have := bits a j
    split at eq <;> split at eq <;> omega
  intro l ll
  have attack (s : Nat) (_live : Live s) (edge : 13*l+s+V=13*(l+(V/13+1))+6)
      (same : Flip.g a (13*l+s)=Flip.g a (13*(l+(V/13+1))+6)) :
      i+U/13<l+(V/13+1) := by
    by_cases z : i+U/13<l+(V/13+1)
    · exact z
    have := B.pos V sv
    have h := along B.mex sv edge
    rw [pre _ (by omega),pre _ (by omega)] at h
    contradiction
  constructor
  · intro m f
    apply attack 10 (by unfold Live;decide) (by omega)
    rw [read _ _ _ (by unfold Live;decide),read _ _ _ (by unfold Live;decide),start ll,f]
    rfl
  intro m f
  apply attack 8 (by unfold Live;decide) (by omega)
  rw [read _ _ _ (by unfold Live;decide),read _ _ _ (by unfold Live;decide),start ll,f]
  rfl

end Oct
