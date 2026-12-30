import Result
namespace ZSix
open PureGame PureGame.Rigidity Delay Seven Oct

set_option maxHeartbeats 1600000
abbrev X (g : Nat → Nat) (i : Nat) := g (13*i+6)
abbrev Y (g : Nat → Nat) (i : Nat) := g (13*i+8)
abbrev Z (g : Nat → Nat) (i : Nat) := g (13*i+10)
abbrev W (g : Nat → Nat) (i : Nat) := g (13*i+12)

structure Field (S : Nat → Prop) (g : Nat → Nat) : Prop extends Board S g where
  tab : ∀ n, min (g n) 4 ∈ P7 (n%13)

variable {S : Nat → Prop} {g : Nat → Nat} {a b r i j : Nat}

theorem fieldOf {A p} (hs : Positive S) (sg : IsSG S g)
    (ch : A ∈ choices7) (pr : Prefix S A) (sf : Avoids S [0,1,6,7,12])
    (pu : Pure g p) : Field S g := by
  have ba := base7 ch pr sf
  exact ⟨makeBoard hs sg ch pr sf pu,palette (by decide) hs sg
    (word_of_prefix hs sg pr (verify7 A ch)) ba.1 ba.2 (test7 A ch)⟩

theorem Field.line (F : Field S g) (k) :
    3≤X g k ∧ 3≤Y g k ∧ 3≤Z g k ∧ 3≤W g k ∧
    X g k≠Y g k ∧ Y g k≠Z g k ∧ Z g k≠W g k := by
  refine ⟨(F.high _).mpr ?_,(F.high _).mpr ?_,(F.high _).mpr ?_,(F.high _).mpr ?_,
    along F.mex F.two ?_,along F.mex F.two ?_,along F.mex F.two ?_⟩
  all_goals first | (unfold Live;omega) | omega

theorem Field.nine (F : Field S g) (ha : Nine S a) (e : i+a=j) :
    Z g i≠X g j ∧ W g i≠Y g j := by
  have := ha.1
  exact ⟨along F.mex ha.2.1 (by omega),along F.mex ha.2.1 (by omega)⟩

theorem Field.four (F : Field S g) (u : S (13*r+4)) (e : i+r=j) :
    X g i≠Z g j ∧ Y g i≠W g j :=
  ⟨along F.mex u (by omega),along F.mex u (by omega)⟩

theorem Field.left (F : Field S g) (v : S (13*b-2)) (hb : 0<b) (e : i+b=j) :
    Y g i≠X g j ∧ Z g i≠Y g j ∧ W g i≠Z g j :=
  ⟨along F.mex v (by omega),along F.mex v (by omega),along F.mex v (by omega)⟩

theorem Field.right (F : Field S g) (u : S (13*r+2)) (e : i+r=j) :
    X g i≠Y g j ∧ Y g i≠Z g j ∧ Z g i≠W g j :=
  ⟨along F.mex u (by omega),along F.mex u (by omega),along F.mex u (by omega)⟩

theorem Field.live (F : Field S g) {x y s} (ss : S s)
    (d : (x%13+s%13)%13=y%13) (same : g x=g y) :
    Live (x%13) ∧ Live (y%13) := by
  have key : ∀ u v : Fin 13, (v.val+13-u.val)%13 ∈ R7 →
      ∀ i ∈ P7 u.val, i ∈ P7 v.val → Live u.val ∧ Live v.val := by
    unfold Live
    decide +kernel
  have safe := F.safe s ss
  simp only [List.mem_cons,List.not_mem_nil] at safe
  apply key ⟨_,Nat.mod_lt x (by decide)⟩ ⟨_,Nat.mod_lt y (by decide)⟩ _ _ (F.tab x)
  · rw [same];exact F.tab y
  change (y%13+13-x%13)%13 ∈ R7
  simp [R7];omega

/-- The only edges to check are those crossing the right boundary between live columns. -/
theorem Field.close (F : Field S g) {q : Nat} (hq : 0<q)
    (size : ∀ s, S s → s<13*q)
    (wall : ∀ i j c d s, i<q → j<q → Live c → Live d → S s →
      13*i+c+s=13*(j+q)+d → g (13*i+c)≠g (13*j+d)) :
    Pure g (13*q) := by
  have h : 0<13*q := by omega
  apply cyclic_pure F.pos F.mex h
  intro n s ss
  rw [← Nat.mod_add_mod n (13*q) s]
  let x := n%(13*q)
  change g x≠g ((x+s)%(13*q))
  have lt : x<13*q := Nat.mod_lt n h
  by_cases l : x+s<13*q
  · rw [Nat.mod_eq_of_lt l]
    exact along F.mex ss rfl
  have := size _ ss
  rw [Nat.mod_eq_sub_mod (show 13*q≤x+s by omega),Nat.mod_eq_of_lt (show x+s-13*q<13*q by omega)]
  intro eq
  let y := x+s-13*q
  obtain ⟨lx,ly⟩ := F.live (x:=x) (y:=y) ss (by unfold y;omega) eq
  apply wall (x/13) (y/13) (x%13) (y%13) s (by omega) (by unfold y;omega) lx ly ss
  · rw [Nat.div_add_mod,Nat.mul_add,Nat.add_right_comm (13*(y/13)),Nat.div_add_mod]
    unfold y;omega
  rwa [Nat.div_add_mod,Nat.div_add_mod]

theorem thin {u v} (ps : Pieces S ten a u v) (ha : 0<a)
    (bak : v%13=9 ∨ v%13=11) : Thin S := by
  intro i j si sj
  have h := (ps _).mp si
  have k := (ps _).mp sj
  simp [ten] at h k
  omega

theorem sumClose (F : Field S g) {u v} (ha : Nine S a) (ps : Pieces S ten a u v)
    (hu : 0<u) (hv : 0<v) (e : u+v=13*(b+r)) (hb : a<b)
    (last : ∀ i, b+r≤i+a → i<b+r → Z g i≠3 ∧ W g i≠4) : Pure g (13*(b+r)) := by
  have pa := ha.1
  have su := (ps u).mpr (.inr (.inr (.inl rfl)))
  have sv := (ps v).mpr (.inr (.inr (.inr rfl)))
  apply F.close (by omega)
  · intro s ss
    have h := (ps _).mp ss
    simp [ten] at h;omega
  intro i j c d s hi hj lc ld ss eq
  unfold Live at lc ld
  rcases (ps s).mp ss with m|m|m|m
  · simp [ten] at m
    omega
  · have l := last i (by omega) hi
    have t := before F.toBoard ha (i:=j) (by omega)
    have pair : (c=10 ∧ d=6) ∨ (c=12 ∧ d=8) := by omega
    rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rw [t.1];exact l.1
    rw [t.2.1];exact l.2
  · exact Ne.symm (along F.mex sv (by omega))
  exact Ne.symm (along F.mex su (by omega))
end ZSix
