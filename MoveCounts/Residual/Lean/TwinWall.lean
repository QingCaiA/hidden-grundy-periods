import Main

namespace Oct
open PureGame PureGame.Rigidity Delay Height13 Seven

theorem cycleMono {f : Nat → Nat} {p q} (pu : Pure f p)
    (down : ∀ i, f (i+q) ≤ f i) (i : Nat) : f (i+q)=f i := by
  have chain (n : Nat) : f (i+q*(n+1))≤f (i+q) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.mul_succ q (n+1),← Nat.add_assoc]
      exact Nat.le_trans (down _) ih
  have h := chain (p-1)
  rw [Nat.sub_add_cancel pu.1,Nat.mul_comm q p,
    times (show From f p 0 from fun n _ => pu.2 n) q i (by omega)] at h
  exact Nat.le_antisymm (down i) h

def X (g : Nat → Nat) (i : Nat) := g (13*i+5)
def Z (g : Nat → Nat) (i : Nat) := g (13*i-1)

structure Grid (g : Nat → Nat) (d a b : Nat) : Prop where
  start : X g 0=2
  first : ∀ i, X g i=2 ∨ 4≤X g i
  second : ∀ i, 0<i → Z g i=2 ∨ 4≤Z g i
  wall : ∀ i, 0<i → X g i≠Z g i ∧ X g (i+d)≠Z g i
  across : ∀ i, X g i≠Z g (i+a) ∧ X g i≠Z g (i+b)
  left : ∀ i v, (v=2 ∨ v=4 ∨ v=5) → v<X g i →
    (0<i ∧ Z g i=v) ∨ (d<i ∧ Z g (i-d)=v)
  right : ∀ i v, 0<i → (v=2 ∨ v=4 ∨ v=5) → v<Z g i →
    (a≤i ∧ X g (i-a)=v) ∨ (b≤i ∧ X g (i-b)=v)
  px : ∃ p, Pure (X g) p ∧ Pure (fun i => Z g (i+1)) p
  da : 0<d
  aa : 0<a
  bb : 0<b

namespace Grid
variable {g : Nat → Nat} {d a b : Nat}
theorem flip (G : Grid g d a b) : Grid g d b a :=
  ⟨G.start,G.first,G.second,G.wall,fun i => (G.across i).symm,G.left,
   fun i v h k l => (G.right i v h k l).symm,G.px,G.da,G.bb,G.aa⟩

theorem route (G : Grid g d a b) {i} (hi : 0<i) (h : X g i=2) :
    (a≤i ∧ X g (i-a)=2) ∨ (b≤i ∧ X g (i-b)=2) := by
  have z := G.second i hi
  have := (G.wall i hi).1
  exact G.right i 2 hi (.inl rfl) (by omega)

theorem lock (G : Grid g d a b) (seed : X g (a+d)=2) :
    ∀ i, X g (i+(a+d))=2 ↔ X g i=2 := by
  have ha := G.aa
  have hb := G.bb
  have up (i) (h : X g i=2) : X g (i+(a+d))=2 := by
    induction i using Nat.strongRecOn with
    | ind i ih =>
      by_cases z : i=0
      · simpa [z] using seed
      by_cases e : X g (i+(a+d))=2
      · exact e
      have := G.first (i+(a+d))
      rcases G.left _ 2 (.inl rfl) (show 2<X g (i+(a+d)) by omega) with ⟨_,u⟩|⟨_,u⟩
      · rcases G.route (by omega) h with ⟨l,t⟩|⟨l,t⟩
        · have w := (G.across (i-a+(a+d))).1
          rw [show i-a+(a+d)+a=i+(a+d) by omega,ih _ (by omega) t] at w
          omega
        have w := (G.across (i-b+(a+d))).2
        rw [show i-b+(a+d)+b=i+(a+d) by omega,ih _ (by omega) t] at w
        omega
      have w := (G.across i).1
      rw [show i+(a+d)-d=i+a by omega] at u
      omega
  obtain ⟨p,hp,_⟩ := G.px
  let f := fun i => min (X g i) 3
  have hf : Pure f p := ⟨hp.1,fun i => by unfold f;rw [hp.2]⟩
  have down (i) : f (i+(a+d))≤f i := by
    unfold f
    have := G.first i
    have := up i
    omega
  intro i
  have e := cycleMono hf down i
  unfold f at e
  omega

theorem full (G : Grid g d a b) (seed : X g (a+d)=2) :
    (∀ i, X g (i+(a+d))=X g i) ∧ (∀ i, 0<i → Z g (i+(a+d))=Z g i) := by
  have ha := G.aa
  have hb := G.bb
  have hd := G.da
  have k := G.lock seed


  have zup (i) (hi : 0<i) (l : Z g i<Z g (i+(a+d))) :
      X g (i+d)=2 ∧ b≤i+(a+d) ∧ X g (i+(a+d)-b)=Z g i := by
    have w := (G.wall i hi).2
    have src (v) (hv : v=2 ∨ v=4 ∨ v=5) (lt : v<Z g (i+(a+d))) :
        X g (i+d)=v ∨ (b≤i+(a+d) ∧ X g (i+(a+d)-b)=v) := by
      have e := G.right (i+(a+d)) v (by omega) hv lt
      rw [show i+(a+d)-a=i+d by omega] at e
      exact e.imp And.right id
    have s := G.second i hi
    have e := src 2 (by decide) (by omega)
    by_cases h : Z g i=2
    · rcases e with u|⟨u,t⟩
      · omega
      obtain ⟨p,pu,pz⟩ := G.px
      have xp : X g (i+(a+d)-b+p*b)=2 := by
        rw [times (show From (X g) p 0 from fun n _ => pu.2 n) b _ (by omega),t]
      have large := Nat.le_mul_of_pos_left b pu.1
      rw [show i+(a+d)-b+p*b=i+p*b-b+(a+d) by omega] at xp
      have r := (k _).mp xp
      have w' := (G.across (i+p*b-b)).2
      rw [show i+p*b-b+b=i+p*b by omega] at w'
      have sub (j) (hj : 0<j) (hj' : Z g j=2) : Z g (j+p*b)=2 := by
        have eq := times (show From (fun i => Z g (i+1)) p 0 from fun n _ => pz.2 n) b (j-1) (by omega)
        dsimp at eq
        rwa [← show j-1+p*b+1=j+p*b by omega,eq,show j-1+1=j by omega]
      exact False.elim (w' (r.trans (sub i hi h).symm))
    have e4 := src 4 (by decide) (by omega)
    by_cases t : Z g i=4
    · omega
    have e5 := src 5 (by decide) (by omega)
    omega


  obtain ⟨p,hp,hz⟩ := G.px
  have steady (i) (hi : 0<i) (ne : X g (i+d)≠2) : Z g (i+(a+d))=Z g i := by
    let f := fun j => if X g (j+1+d)=2 then 0 else Z g (j+1)
    have pe : Pure f p := by
      refine ⟨hp.1,fun j => ?_⟩
      have z : Z g (j+p+1)=Z g (j+1) := hz.2 j
      unfold f
      rw [z,show j+p+1+d=j+1+d+p by omega,hp.2]
    have dn (j) : f (j+(a+d))≤f j := by
      unfold f
      rw [show j+(a+d)+1+d=j+1+d+(a+d) by omega,
        show j+(a+d)+1=j+1+(a+d) by omega]
      simp only [k]
      split
      · exact Nat.le_refl _
      next v => exact Nat.le_of_not_lt fun l => v (zup _ (by omega) l).1
    have e := cycleMono pe dn (i-1)
    unfold f at e
    simp only [show i-1+(a+d)+1=i+(a+d) by omega,show i-1+1=i by omega,
      show i+(a+d)+d=i+d+(a+d) by omega,k,ite_eq_right ne] at e
    exact e
  have down (i) : X g (i+(a+d))≤X g i := by
    induction i using Nat.strongRecOn with
    | ind i ih =>
      apply Nat.le_of_not_lt
      intro l
      have s := G.first i
      have u := k i
      have src (v) (hv : v=2 ∨ v=4 ∨ v=5) (lt : v<X g (i+(a+d))) :
          (0<i+(a+d) ∧ Z g (i+(a+d))=v) ∨ Z g (i+a)=v := by
        have e := G.left (i+(a+d)) v hv lt
        rw [show i+(a+d)-d=i+a by omega] at e
        exact e.imp id And.right
      have e := src 2 (by decide) (by omega)
      have f := src 4 (by decide) (by omega)
      have c := (G.across i).1
      have four : X g i=4 := by
        by_cases v : X g i=4
        · exact v
        have w := src 5 (by decide) (by omega)
        omega
      have val : Z g (i+(a+d))=4 := by omega
      have hi : 0<i := by
        have := G.start
        by_cases r : i=0
        · subst i;omega
        omega
      have z := G.second i hi
      have ac := (G.wall i hi).1
      have d2 : X g (i+d)=2 := by
        by_cases r : X g (i+d)=2
        · exact r
        have := steady i hi r
        omega
      have neq := (G.wall i hi).2
      rcases G.right i 4 hi (by decide) (by omega) with ⟨le,w⟩|⟨le,w⟩
      · have v := k (i-a)
        rw [show i-a+(a+d)=i+d by omega] at v
        omega
      have hh := ih (i-b) (by omega)
      have k' := k (i-b)
      have j := (G.across (i-b+(a+d))).2
      rw [show i-b+(a+d)+b=i+(a+d) by omega] at j
      have := G.first (i-b+(a+d))
      omega
  have eq := cycleMono hp down
  refine ⟨eq,?_⟩
  have dn (j) : Z g (j+(a+d)+1) ≤ Z g (j+1) := by
    rw [show j+(a+d)+1=j+1+(a+d) by omega]
    apply Nat.le_of_not_lt
    intro l
    obtain ⟨_,le,e⟩ := zup (j+1) (by omega) l
    have large := Nat.le_mul_of_pos_left b hp.1
    have shift := times (show From (X g) p 0 from fun n _ => hp.2 n) b (j+1+(a+d)-b) (by omega)
    rw [show j+1+(a+d)-b+p*b=j+1+p*b-b+(a+d) by omega,eq,e] at shift
    have t := (G.across (j+1+p*b-b)).2
    have z := times (show From (fun i => Z g (i+1)) p 0 from fun n _ => hz.2 n) b j (by omega)
    dsimp at z
    rw [show j+1+p*b-b+b=j+p*b+1 by omega,z] at t
    contradiction
  intro i hi
  have h := cycleMono hz (q:=a+d) dn (i-1)
  rwa [show i-1+(a+d)+1=i+(a+d) by omega,show i-1+1=i by omega] at h

end Grid
end Oct
