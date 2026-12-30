import First

namespace Seven
open PureGame PureGame.Rigidity Delay Height13

/-- In the exceptional rightward case, A has a single possible high
    neighbour. If C saw both 3 and 4, two B entries would display them
    and the A next to the earlier B would have to avoid both. -/
theorem capC {S g a b} (B : Board S g) (ha : Nine S a) (hb : 0<b)
    (sb : S (13*b+2)) (all : ∀ s, S s → s∈ten ∨ s=13*a-4 ∨ s=13*b+2) (i) :
    g (13*i+10)≤4 := by
  have pos := ha.1
  have cap (k : Nat) : g (13*k+6)≤4 := by
    by_cases h : g (13*k+6)≤4
    · exact h
    have src (v : Nat) (hv : v=3 ∨ v=4) : g (13*k+6-(13*a-4))=v := by
      obtain ⟨j,c,s,ss,hc,e,f⟩ := B.reach (i:=k) (r:=6) (by decide)
        (show 3≤v by omega) (by omega)
      have t := all s ss
      simp [ten] at t
      unfold Live at hc
      rwa [show 13*k+6-(13*a-4)=13*j+c by omega]
    have := src 3 (by decide)
    have := src 4 (by decide)
    omega
  by_cases h : g (13*i+10)≤4
  · exact h
  have src (v : Nat) (hv : v=3 ∨ v=4) :
      g (13*i+8)=v ∨ (b≤i ∧ g (13*(i-b)+8)=v) := by
    obtain ⟨j,c,s,ss,hc,e,f⟩ := B.reach (i:=i) (r:=10) (by decide)
      (show 3≤v by omega) (by omega)
    have t := all s ss
    simp [ten] at t
    unfold Live at hc
    have : 13*j+c=13*i+8 ∨ (b≤i ∧ 13*j+c=13*(i-b)+8) := by omega
    rcases this with d|⟨u,d⟩
    · left; rwa [← d]
    right; exact ⟨u,by rwa [← d]⟩
  have x := src 3 (by decide)
  have y := src 4 (by decide)
  have bi : b≤i := by omega
  have ne : g (13*(i-b)+6) ≠ g (13*i+8) := along B.mex sb (by omega)
  have ne' : g (13*(i-b)+6) ≠ g (13*(i-b)+8) := along B.mex B.two (by omega)
  have := cap (i-b)
  have := (B.high (13*(i-b)+6)).mpr (by unfold Live;omega)
  omega

theorem forbidRight {S g a b j d} (B : Board S g) (ha : Nine S a)
    (sb : S (13*b+2)) (hb : 0<b) (hd : 0<d) (le : d≤a) (e : d+j=b)
    (all : ∀ s, S s → s∈ten ∨ s=13*a-4 ∨ s=13*b+2)
    (z : g (13*j+12)=4) : False := by
  obtain ⟨i,h⟩ := B.wrap d
  have front := before B ha (i:=a-d) (by omega)
  have c3 : g (13*i+10) ≠ 3 := fun w =>
    h _ 10 (13*(a-d)+6) ha.2.1 (by omega) (w.trans front.1.symm)
  have c4 : g (13*i+10) ≠ 4 := fun w =>
    h _ 10 (13*j+12) sb (by omega) (w.trans z.symm)
  have := capC B ha hb sb all i
  have := (B.high (13*i+10)).mpr (by unfold Live;omega)
  omega

theorem forbidSecond {S g a b j d} (B : Board S g) (ha : Nine S a) (thin : Thin S)
    (sb : S (13*b-4)) (hd : 0<d) (le : d≤a) (e : d+j=b)
    (x : g (13*j+6)=4) (y : g (13*j+8)=3) : False := by
  obtain ⟨i,h⟩ := B.wrap d
  have front := before B ha (i:=a-d) (by omega)
  exact B.obstruction i thin
    (fun w => h _ 10 (13*(a-d)+6) ha.2.1 (by omega) (w.trans front.1.symm))
    (fun w => h _ 10 (13*j+6) sb (by omega) (w.trans x.symm))
    (fun w => h _ 12 (13*j+8) sb (by omega) (w.trans y.symm))
    (fun w => h _ 12 (13*(a-d)+8) ha.2.1 (by omega) (w.trans front.2.1.symm))

end Seven
