import Gap

/- The smaller lag a suffices for the anchor. This uses no bound on the
   values of the two active columns and no coprimality assumption. -/
namespace Oct.SeedLift
open PureGame PureGame.Rigidity Delay Height13 Seven

variable {g : Nat → Nat} {d a b : Nat}

theorem delayed (G : Grid g d a b) {n : Nat} (h : X g n=2) (lo : d<n) :
    ∃ t, X g t=2 ∧ (n=t+a+d ∨ n=t+b+d) := by
  have z := G.second (n-d) (by omega)
  have w := (G.wall (n-d) (by omega)).2
  rw [Nat.sub_add_cancel (by omega : d≤n)] at w
  rcases G.right (n-d) 2 (by omega) (.inl rfl) (by omega) with ⟨_,e⟩ | ⟨_,e⟩
  · exact ⟨_,e,.inl (by omega)⟩
  · exact ⟨_,e,.inr (by omega)⟩

/-- Compare two representations along the delayed edge. -/
theorem diff {i j k l : Nat} (ab : a<b) (cap : i*a≤d+a) (ka : k*a≤i*a)
    (edge : i*a+j*b = k*a+l*b+a+d ∨ i*a+j*b = k*a+l*b+b+d) :
    Span a b (a+d) := by
  have cmp : l*b≤j*b := by omega
  rcases edge with e|e
  · refine ⟨i-k,j-l,?_⟩
    rw [Nat.sub_mul,Nat.sub_mul]
    omega
  have lt : l<j := by
    by_cases z : l<j
    · exact z
    have := Nat.mul_le_mul_right b (show j≤l by omega)
    omega
  have v := Nat.mul_le_mul_right b lt
  rw [Nat.succ_mul] at v
  refine ⟨i-k+1,j-(l+1),?_⟩
  rw [Nat.succ_mul,Nat.sub_mul,Nat.sub_mul,Nat.succ_mul]
  omega

/-- If a+d were a gap, every occurrence would have a bounded a-coordinate. -/
theorem strip (G : Grid g d a b) (ab : a<b) (gap : ¬ Span a b (a+d))
    (n : Nat) (h : X g n=2) : ∃ i j : Nat, n=i*a+j*b ∧ i*a≤d := by
  have ha := G.aa
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases ini : n=0
    · exact ⟨0,0,by simp [ini],by simp⟩
    rcases G.route (by omega) h with ⟨h₁,r⟩|⟨h₂,r⟩
    · obtain ⟨i,j,v,le⟩ := ih _ (by omega) r
      have eq : n=(i+1)*a+j*b := by rw [Nat.succ_mul]; omega
      refine ⟨i+1,j,eq,?_⟩
      by_cases small : (i+1)*a≤d
      · exact small
      obtain ⟨t,hit,rel⟩ := delayed G h (by omega)
      have short : t<n := by omega
      obtain ⟨k,l,vt,kl⟩ := ih t short hit
      rw [eq,vt] at rel
      exact False.elim (gap (diff ab (by rw [Nat.succ_mul];omega) (by omega) rel))
    obtain ⟨i,j,v,le⟩ := ih _ (by omega) r
    exact ⟨i,j+1,by rw [Nat.succ_mul];omega,le⟩

/-- Move the last initial multiple of a by a multiple of both b and the
    period. Its charged predecessor cannot have a larger a-coordinate. -/
theorem forced (G : Grid g d a b) (ab : a<b) : X g (a+d)=2 := by
  apply (G.seedTest ab).mpr
  apply Classical.byContradiction
  intro gap
  obtain ⟨p,hp,_⟩ := G.px
  have ha := G.aa
  let i := d/a
  let j := p*(d+1)
  have cap : i*a≤d := Nat.div_mul_le_self d a
  have base : X g (i*a)=2 := G.front cap ⟨i,0,by simp⟩
  have hit : X g (i*a+j*b)=2 := by
    change X g (i*a+p*(d+1)*b)=2
    rw [Nat.mul_assoc, times (show From (X g) p 0 from fun n _ => hp.2 n) ((d+1)*b) (i*a) (by omega)]
    exact base
  have bj : d+1≤j := Nat.le_mul_of_pos_left _ hp.1
  have big := Nat.le_mul_of_pos_right j G.bb
  obtain ⟨t,ht,e⟩ := delayed G hit (by omega)
  obtain ⟨k,l,v,le⟩ := strip G ab gap t ht
  rw [v] at e
  have ki : k≤i := (Nat.le_div_iff_mul_le ha).mpr le
  exact gap (diff ab (by omega) (Nat.mul_le_mul_right a ki) e)

theorem four {L : List Nat} {p M} (hs : Positive (Delay.mem L))
    (sg : IsSG (Delay.mem L) g) (pr : Prefix (Delay.mem L) choice4)
    (safe : Avoids (Delay.mem L) [0,1,3,4,9,10,12])
    (ub : ∀ s, Delay.mem L s → s≤M) (pu : Pure g p) (least : Least g p)
    (small : L.length≤8) : p ≤ max 13 (2*M+8) := by
  apply Nat.le_of_not_gt
  intro large
  obtain ⟨d,a,b,lay⟩ := layout hs sg pr safe ub least (by omega) (by omega) small
  obtain ⟨G,st⟩ := build hs sg pr safe pu lay
  obtain ⟨hd,ha,ab,eq⟩ := lay
  have v := period G st (forced G ab)
  have t := least.2 _ (asTail v)
  have u := ub _ ((eq (13*d+6)).mpr (.inr (.inl rfl)))
  have w := ub _ ((eq (13*a-6)).mpr (.inr (.inr (.inl rfl))))
  omega

end Oct.SeedLift
