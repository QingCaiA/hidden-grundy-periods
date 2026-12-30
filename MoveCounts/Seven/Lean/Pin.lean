import Right

namespace Seven
open PureGame PureGame.Rigidity Delay Height13

set_option maxHeartbeats 1800000

theorem direction {a i j t r c} (hr : Live r) (hc : Live c)
    (xy : 13*i+r+t=13*j+c) (il : i<a)
    (eq : Flip.g a (13*i+r)=Flip.g a (13*j+c))
    (ok : t%13≠0) (ok' : t%13≠6) (ok'' : t%13≠7)
    (no4 : t%13≠4) (min9 : t%13=9 → 13*a-4≤t) :
    a≤j ∧ (((t=13*(j-i)+2 ∨ t=13*(j-i)-2) ∧ phase a (j-a)=3) ∨
      (t=13*(j-i)-4 ∧ phase a (j-a)=4)) := by
  rw [read _ _ _ hr,read _ _ _ hc,start il] at eq
  have shape : ((t=13*(j-i)+2 ∨ t=13*(j-i)-2) ∧ phase a j=4) ∨
      (t=13*(j-i)-4 ∧ a≤j ∧ phase a j=3) := by
    have := bits a j
    unfold Live at hr hc
    split at eq <;> split at eq <;> omega
  have ja : a≤j := by
    by_cases lt : j<a
    · have := start lt
      omega
    omega
  have v := swap (a:=a) (by omega) (j-a)
  rw [Nat.sub_add_cancel ja] at v
  have := bits a (j-a)
  omega

/-- With no move 4 mod 13, purity forces the complete alternating word.
    The second delay is arbitrary and is not assumed to be proportional to a. -/
theorem locked {L : List Nat} {g a} (B : Board (Delay.mem L) g)
    (ha : Nine (Delay.mem L) a) (thin : Thin (Delay.mem L))
    (sub : ∀ x ∈ ten, Delay.mem L x) (small : L.length≤7)
    (no4 : ∀ s, Delay.mem L s → s%13≠4) : g=Flip.g a := by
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
  · have all (s) (ss : Delay.mem L s) : s∈ten ∨ s=13*a-4 ∨ s=13*b+2 := by
      by_cases k : s∈ten
      · exact .inl k
      by_cases l : s=13*a-4
      · exact .inr (.inl l)
      exact .inr (.inr ((budget small ha sub (.inl rfl) ss st k nt l dt).trans u))
    exact forbidRight B ha (b:=b) (by rwa [← show t=13*b+2 from u]) hb hd le add all (by omega)
  · exact forbidLeft B ha thin (b:=b) (by rwa [← show t=13*b-2 from u]) hb hd le add
      (by omega) (by omega)
  exact forbidSecond B ha thin (b:=b) (by rwa [← show t=13*b-4 from u]) hd le add
    (by omega) (by omega)

end Seven
