import TwinWall
namespace Oct
open PureGame PureGame.Rigidity Delay Height13 Seven

def Layout (S : Nat → Prop) (d a b : Nat) :=
  0<d ∧ 2≤a ∧ a<b ∧ ∀ s, S s ↔ s∈F4 ∨ s=13*d+6 ∨ s=13*a-6 ∨ s=13*b-6

theorem layout2 {L : List Nat} {g p M} (pos : Positive (Delay.mem L))
    (sg : IsSG (Delay.mem L) g) (pr : Prefix (Delay.mem L) choice4)
    (safe : Avoids (Delay.mem L) [0,1,3,4,9,10,12])
    (ub : ∀ s, Delay.mem L s → s≤M) (least : Least g p)
    (big : M+6<p) (long : 13<p) (sm : L.length≤8) :
    ∃ d a b, Layout (Delay.mem L) d a b := by
  obtain ⟨base,u,v,w,su,mu,ne,sv,mv,sw,mw,nw⟩ :=
    many4 pos sg pr safe ub least long (by omega)
  have nd : (u::v::w::F4).Nodup := by
    simp only [List.nodup_cons,List.mem_cons]
    have nu : u ∉ F4 := by simp [F4];omega
    have nv : v ∉ F4 := by simp [F4];omega
    have nx : w ∉ F4 := by simp [F4];omega
    exact ⟨fun h => h.elim (by omega) (fun i => i.elim (by omega) nu),
      fun h => h.elim (by omega) nv,nx,by decide⟩
  have inc : u::v::w::F4 ⊆ L := by
    intro i h
    simp only [List.mem_cons] at h
    rcases h with rfl|rfl|rfl|h
    · exact su
    · exact sv
    · exact sw
    exact base i h
  have low : ¬Delay.mem L 7 := fun h => (show 7∉choice4 by decide) ((pr 7 (by decide)).mp h)
  have v7 : v≠7 := fun h => low (h ▸ sv)
  have w7 : w≠7 := fun h => low (h ▸ sw)
  refine ⟨u/13,min v w/13+1,max v w/13+1,by omega,by omega,by omega,?_⟩
  intro s
  have iff : Delay.mem L s ↔ s∈u::v::w::F4 := by
    refine ⟨fun ss => ?_, fun m => inc m⟩
    apply Classical.byContradiction
    intro no
    have h : (s::u::v::w::F4).Nodup := List.nodup_cons.mpr ⟨no,nd⟩
    have sub : s::u::v::w::F4 ⊆ L := by
      intro i hi
      rcases List.mem_cons.mp hi with rfl|h
      · exact ss
      exact inc h
    have : 9≤L.length := h.length_le_of_subset sub
    omega
  rw [iff]
  simp [F4]
  rcases Nat.lt_or_ge v w with h|h
  · rw [Nat.min_eq_left (by omega),Nat.max_eq_right (by omega)];omega
  rw [Nat.min_eq_right (by omega),Nat.max_eq_left (by omega)];omega

theorem layout {L : List Nat} {g p M} (pos : Positive (Delay.mem L))
    (sg : IsSG (Delay.mem L) g) (pr : Prefix (Delay.mem L) choice4)
    (safe : Avoids (Delay.mem L) [0,1,3,4,9,10,12])
    (ub : ∀ s, Delay.mem L s → s≤M) (least : Least g p)
    (big : 2*M+8<p) (long : 13<p) (sm : L.length≤8) :
    ∃ d a b, Layout (Delay.mem L) d a b := by
  exact layout2 pos sg pr safe ub least (by omega) long sm

def Static (g : Nat → Nat) := ∀ n, n%13≠5 → n%13≠12 → g n=get block4 (n%13)

set_option maxHeartbeats 2000000

theorem build {S g p d a b} (pos : Positive S) (sg : IsSG S g)
    (pr : Prefix S choice4) (safe : Avoids S [0,1,3,4,9,10,12])
    (pu : Pure g p) (lay : Layout S d a b) : Grid g d a b ∧ Static g := by
  obtain ⟨hd,ha,hb,lay⟩ := lay
  have base := base4 pr safe
  have hw := word_of_prefix pos sg pr verify4
  have tab := palette (by decide) pos sg hw base.1 base.2 test4
  have fixed : Static g := by
    intro n x y
    have h := tab n
    simp [P4,x,y] at h
    have l : ∀ r : Fin 13, get block4 r.val<4 := by decide +kernel
    have t : get block4 (n%13)<4 := l ⟨_,by omega⟩
    omega
  have live (n) (v : Nat) (hv : v=2 ∨ v=4 ∨ v=5) (e : g n=v) :
      n%13=5 ∨ n%13=12 ∨ n%13=8 ∨ n%13=9 := by
    by_cases z : n%13=5 ∨ n%13=12
    · omega
    have l : ∀ r : Fin 13, (get block4 r.val=2 ∨ get block4 r.val=4 ∨
        get block4 r.val=5) → r.val=5 ∨ r.val=12 ∨ r.val=8 ∨ r.val=9 := by decide +kernel
    rw [fixed n (by omega) (by omega)] at e
    exact l ⟨_,by omega⟩ (e.symm ▸ hv)
  have six := base.1 6 (by decide)
  have u := (lay (13*d+6)).mpr (.inr (.inl rfl))
  have v := (lay (13*a-6)).mpr (.inr (.inr (.inl rfl)))
  have w := (lay (13*b-6)).mpr (.inr (.inr (.inr rfl)))
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,hd,by omega,by omega⟩,fixed⟩
  · change g 5=2
    rw [← hw.2 5 (by decide)];rfl
  · intro i
    have h := tab (13*i+5)
    simp [P4,show (13*i+5)%13=5 by omega] at h
    unfold X
    omega
  · intro i hi
    have h := tab (13*i-1)
    simp [P4,show (13*i-1)%13=12 by omega] at h
    unfold Z
    omega
  · intro i hi
    unfold X Z
    exact ⟨Ne.symm (along sg six (by omega)),Ne.symm (along sg u (by omega))⟩
  · intro i
    unfold X Z
    exact ⟨along sg v (by omega),along sg w (by omega)⟩
  · intro i k hk lt
    obtain ⟨s,ss,le,e⟩ := (sg (13*i+5)).2 k lt
    have r := live _ _ hk e
    have l := (lay s).mp ss
    simp [F4] at l
    unfold Z
    have opt : (0<i ∧ 13*i+5-s=13*i-1) ∨ (d<i ∧ 13*i+5-s=13*(i-d)-1) := by omega
    rcases opt with ⟨j,r⟩|⟨j,r⟩
    · exact .inl ⟨j,r ▸ e⟩
    exact .inr ⟨j,r ▸ e⟩
  · intro i k hi hk lt
    obtain ⟨s,ss,le,e⟩ := (sg (13*i-1)).2 k lt
    have r := live _ _ hk e
    have l := (lay s).mp ss
    simp [F4] at l
    unfold X
    have opt : (a≤i ∧ 13*i-1-s=13*(i-a)+5) ∨ (b≤i ∧ 13*i-1-s=13*(i-b)+5) := by omega
    rcases opt with ⟨j,r⟩|⟨j,r⟩
    · exact .inl ⟨j,r ▸ e⟩
    exact .inr ⟨j,r ▸ e⟩
  · have per := times (show From g p 0 from fun n _ => pu.2 n) 13
    refine ⟨p,⟨pu.1,fun i => ?_⟩,⟨pu.1,fun i => ?_⟩⟩
    · unfold X
      rw [show 13*(i+p)+5=13*i+5+p*13 by omega, per _ (by omega)]
    change g (13*(i+p+1)-1)=g (13*(i+1)-1)
    rw [show 13*(i+p+1)-1=13*(i+1)-1+p*13 by omega,per _ (by omega)]

theorem period {g d a b} (G : Grid g d a b) (stat : Static g)
    (e : X g (a+d)=2) : Pure g (13*(a+d)) := by
  obtain ⟨hx,hz⟩ := G.full e
  refine ⟨by have := G.aa;omega,fun i => ?_⟩
  by_cases x : i%13=5
  · have t := hx (i/13)
    unfold X at t
    rwa [show 13*(i/13+(a+d))+5=i+13*(a+d) by omega,show 13*(i/13)+5=i by omega] at t
  by_cases y : i%13=12
  · have t := hz (i/13+1) (by omega)
    unfold Z at t
    rwa [show 13*(i/13+1+(a+d))-1=i+13*(a+d) by omega,show 13*(i/13+1)-1=i by omega] at t
  rw [stat i x y,stat _ (by omega) (by omega),show (i+13*(a+d))%13=i%13 by omega]

end Oct
