import Profiles
namespace Delay
open PureGame PureGame.Rigidity

theorem along {S g x y s} (hg : IsSG S g) (hs : S s) (eq : x+s=y) : g x ≠ g y := by
  have h := (hg y).1 s hs (by omega)
  rwa [show y-s=x by omega] at h

theorem lock4 {S g s} (hg : IsSG S g) (six : S 6) (move : S s) (mod : s%13=7)
    (rows : ∀ i r, r<13 → g (13*i+r) ∈ P4 r) : Pure g (s+6) := by
  have x (i) : g (13*i+5)=2 ∨ g (13*i+5)=4 := by
    simpa [P4] using rows i 5 (by decide)
  have y (i) : g (13*i+12)=2 ∨ g (13*i+12)=4 := by
    simpa [P4] using rows i 12 (by decide)
  let k := s/13+1
  have e : s+6=13*k := by unfold k;omega
  have rx (i) : g (13*i+5)=g (13*(i+k)+5) :=
    two_edges (x i) (y (i+s/13)) (x (i+k)) (along hg move (by omega)) (along hg six (by omega))
  have ry (i) : g (13*i+12)=g (13*(i+k)+12) :=
    two_edges (y i) (x (i+1)) (y (i+k)) (along hg six (by omega)) (along hg move (by omega))
  have row (i r) (lt : r<13) : g (13*i+r) = g (13*(i+k)+r) := by
    by_cases a : r=5
    · subst r; exact rx i
    by_cases b : r=12
    · subst r; exact ry i
    have u := rows i r lt
    have v := rows (i+k) r lt
    simp [P4,a,b] at u v
    exact u.trans v.symm
  refine ⟨by omega,fun n => ?_⟩
  have t := row (n/13) (n%13) (by omega)
  rwa [show 13*(n/13)+n%13=n by omega,show 13*(n/13+k)+n%13=n+(s+6) by omega,eq_comm] at t

theorem lock7 {S g s} (hg : IsSG S g) (two : S 2) (move : S s)
    (mod : s%13=4 ∨ s%13=9) (four : s ≠ 4)
    (rows : ∀ i r, r<13 → g (13*i+r) ∈ P7 r) :
    (s%13=4 ∧ Pure g (2*(s-4))) ∨ (s%13=9 ∧ Pure g (2*(s+4))) := by
  have bit (i r : Nat) (h : r=6 ∨ r=8 ∨ r=10 ∨ r=12) :
      g (13*i+r)=3 ∨ g (13*i+r)=4 := by
    simpa only [P7,ite_eq_left h,List.mem_cons,List.not_mem_nil,or_false] using rows i r (by omega)
  have x i := bit i 6 (by decide)
  have y i := bit i 8 (by decide)
  have z i := bit i 10 (by decide)
  have w i := bit i 12 (by decide)
  have e1 (i) : g (13*i+6) ≠ g (13*i+8) := along hg two (by omega)
  have e2 (i) : g (13*i+8) ≠ g (13*i+10) := along hg two (by omega)
  have e3 (i) : g (13*i+10) ≠ g (13*i+12) := along hg two (by omega)
  have same i := two_edges (x i) (y i) (z i) (e1 i) (e2 i)
  have other i := two_edges (y i) (z i) (w i) (e2 i) (e3 i)
  have key (i j) (h : g (13*i+6) = g (13*j+6)) (r) (hr : r<13) :
      g (13*i+r)=g (13*j+r) := by
    have hy := two_edges (y i) (x i) (y j) (Ne.symm (e1 i)) (by rw [h];exact e1 j)
    by_cases t : r=6 ∨ r=8 ∨ r=10 ∨ r=12
    · rcases t with rfl|rfl|rfl|rfl
      · exact h
      · exact hy
      · rw [← same i, ← same j, h]
      · rw [← other i, ← other j, hy]
    have u := rows i r hr
    have v := rows j r hr
    simp [P7,t] at u v
    exact u.trans v.symm
  rcases mod with h|h
  · left
    refine ⟨h,?_⟩
    rw [show 2*(s-4)=13*(2*(s/13)) by omega]
    exact swap_bound (u:=6) (v:=10) hg (by decide) (by omega)
      (by rwa [show 13*(s/13)+10-6=s by omega]) (by omega) x (fun i => (same i).symm) key
  · right
    refine ⟨h,?_⟩
    rw [show 2*(s+4)=13*(2*(s/13+1)) by omega]
    apply swap_bound (u:=10) (v:=6) hg (by decide) (by omega)
      (by rwa [show 13*(s/13+1)+6-10=s by omega]) (by omega) z same
    intro i j h
    apply key
    rwa [same i,same j]

theorem asTail {g : Nat → Nat} {p} (h : Pure g p) : Tail g p :=
  ⟨h.1,0,fun n _ => h.2 n⟩

theorem fiveTail : Tail fiveValue 13 :=
  five_tail (S:=fun s => s ∈ F4) (fun _ => Iff.rfl) (five_isSG (fun _ => Iff.rfl))

/-- No budget on the number of moves. Even an infinite rule has a
    periodic tail under the height cap. -/
theorem low_structure {S g} (hs : Positive S) (hg : IsSG S g)
    (hp : Pure (fun n => g n=0) 13) (cap : ∀ n, g n ≤ 4) :
    Pure g 13 ∨ g=fiveValue ∨
    (∃ s, S s ∧ s%13=7 ∧ Pure g (s+6)) ∨
    (∃ s, S s ∧ s%13=4 ∧ Pure g (2*(s-4))) ∨
    (∃ s, S s ∧ s%13=9 ∧ Pure g (2*(s+4))) := by
  by_cases h : Pure g 13
  · exact .inl h
  right
  rcases (classify13 hs hg).mp ⟨hp,h⟩ with
      ⟨⟨A,a,b⟩,c,s,ss,mod⟩ | ⟨a,b⟩
  · have base := base7 a b c
    have rows := pal7 a hs hg base (word_of_prefix hs hg b (verify7 A a)) cap
    have t : 2 ∈ A ∧ 4 ∉ A := (show ∀ t ∈ choices7, 2 ∈ t ∧ 4 ∉ t by decide +kernel) A a
    have two := (b 2 (by decide)).mpr t.1
    have four : s≠4 := by rintro rfl; exact t.2 ((b 4 (by decide)).mp ss)
    rcases lock7 hg two ss mod four rows with u|u
    · exact .inr (.inr (.inl ⟨s,ss,u⟩))
    · exact .inr (.inr (.inr ⟨s,ss,u⟩))
  · have base := base4 a b
    by_cases e : ∃ s, S s ∧ s%13=7
    · obtain ⟨s,ss,m⟩ := e
      have rows := pal4 hs hg base (word_of_prefix hs hg a verify4) cap
      exact .inr (.inl ⟨s,ss,m,lock4 hg (base.1 6 (by decide)) ss m rows⟩)
    exact .inl (unchanged4 hs hg base (fun s ss m => e ⟨s,ss,m⟩))

theorem low_bound {S g M} (hs : Positive S) (hg : IsSG S g)
    (hp : Pure (fun n => g n=0) 13) (cap : ∀ n, g n ≤ 4) (m : ∀ s, S s → s≤M) :
    ∃ p, Tail g p ∧ (p=13 ∨ p ≤ 2*M+8) := by
  rcases low_structure hs hg hp cap with h|e|⟨s,ss,_,h⟩|⟨s,ss,_,h⟩|⟨s,ss,_,h⟩
  · exact ⟨_,asTail h,.inl rfl⟩
  · exact ⟨_,e.symm ▸ fiveTail,.inl rfl⟩
  all_goals exact ⟨_,asTail h,.inr (by have := m s ss;omega)⟩
end Delay
