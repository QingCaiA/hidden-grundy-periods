import PureGame.Rigidity
namespace Delay
open PureGame PureGame.Rigidity

/-- Each entry is a possible value after truncating at H. The short moves
    in F are mandatory. R is an upper bound on the residues of all moves.
    The first row is checked separately, so even a backwards crossing of
    a row boundary by a mandatory move is allowed in the certificate. -/
def Test (B H : Nat) (F R : List Nat) (w : List Nat) (P : Nat → List Nat) : Prop :=
  (∀ s ∈ F, s < B) ∧ (∀ i : Fin B, min (get w i.val) H ∈ P i.val) ∧
  ∀ i : Fin B, ∀ v : Fin (H+1), v.val ∉ P i.val →
    (v.val < H ∧ ∃ s ∈ F, P ((i.val+B-s)%B) = [v.val]) ∨
    (∃ u : Fin H, u.val < v.val ∧ ∀ r ∈ R, u.val ∉ P ((i.val+B-r)%B))

noncomputable instance (B H : Nat) (F R w : List Nat) (P : Nat → List Nat) :
    Decidable (Test B H F R w P) := by unfold Test; infer_instance

theorem back_mod {B n s : Nat} (hb : 0<B) (h : s ≤ n) :
    (n-s)%B = (n%B+B-s%B)%B := by
  have d : (n-s)+s%B = n%B + B * (n/B-s/B) := by
    rw [Nat.mul_sub]
    have : B * (s/B) ≤ B * (n/B) := Nat.mul_le_mul_left B (Nat.div_le_div_right h)
    have := Nat.mod_add_div n B
    have := Nat.mod_add_div s B
    omega
  have u : (n-s)+B = n%B+B-s%B + B * (n/B-s/B) := by
    have := Nat.mod_lt s hb
    omega
  rw [← Nat.add_mod_right (n-s) B, u, Nat.add_mul_mod_self_left]

theorem palette {B H : Nat} {F R w : List Nat} {P : Nat → List Nat}
    {S g} (hb : 0<B) (hs : Positive S) (hg : IsSG S g)
    (hw : Word w g B) (hf : ∀ s ∈ F, S s) (hr : ∀ s, S s → s%B ∈ R)
    (hc : Test B H F R w P) (n : Nat) : min (g n) H ∈ P (n%B) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases small : n<B
    · rw [Nat.mod_eq_of_lt small, ← hw.2 _ small]
      exact hc.2.1 ⟨n,small⟩
    apply Classical.byContradiction
    intro bad
    rcases hc.2.2 ⟨n%B,Nat.mod_lt n hb⟩ ⟨min (g n) H,by omega⟩ bad with
      ⟨lo,s,sm,eq⟩ | ⟨u,lt,absent⟩
    · change min (g n) H < H at lo
      change P ((n%B+B-s)%B) = [min (g n) H] at eq
      have ss := hf s sm
      have := hc.1 s sm
      have pos := hs _ ss
      have t := ih (n-s) (by omega)
      rw [back_mod hb (by omega)] at t
      rw [Nat.mod_eq_of_lt (show s<B by omega), eq, List.mem_singleton] at t
      exact (hg n).1 s ss (by omega) (by omega)
    · change u.val < min (g n) H at lt
      obtain ⟨s,ss,sn,e⟩ := (hg n).2 u.val (by omega)
      have := hs _ ss
      have t := ih (n-s) (by omega)
      rw [e, Nat.min_eq_left (by omega : u.val ≤ H), back_mod hb sn] at t
      exact absent _ (hr s ss) t

/-- Two successive applications of an edge between two-colour positions
    force equality. The two edges can come from different moves. -/
theorem two_edges {a b x y z : Nat}
    (hx : x=a ∨ x=b) (hy : y=a ∨ y=b) (hz : z=a ∨ z=b)
    (h₁ : x ≠ y) (h₂ : y ≠ z) : x=z := by omega

/-- A row is determined by a two-valued column. A long move joining
    equal copies of this column forces a swap after q rows. -/
theorem swap_bound {g S B a b u v q} (hg : IsSG S g)
    (hb : 0<B) (hq : 0<q) (edge : S (B*q+v-u)) (dir : u≤B*q+v)
    (bits : ∀ i, g (B*i+u)=a ∨ g (B*i+u)=b)
    (copy : ∀ i, g (B*i+v)=g (B*i+u))
    (key : ∀ i j, g (B*i+u)=g (B*j+u) → ∀ r, r<B → g (B*i+r)=g (B*j+r)) :
    Pure g (B*(2*q)) := by
  have ne (i) : g (B*i+u) ≠ g (B*(i+q)+u) := by
    rw [← copy (i+q), Nat.mul_add]
    have e := (hg (B*i+B*q+v)).1 _ edge (by omega)
    rwa [show B*i+B*q+v-(B*q+v-u) = B*i+u by omega] at e
  refine ⟨Nat.mul_pos hb (by omega),fun n => ?_⟩
  have h := two_edges (bits (n/B)) (bits (n/B+q)) (bits (n/B+q+q)) (ne _) (ne _)
  have eq := key _ _ h (n%B) (Nat.mod_lt n hb)
  rw [Nat.mul_add, Nat.mul_add, Nat.div_add_mod] at eq
  have := Nat.div_add_mod n B
  rw [show 2*q=q+q by omega,Nat.mul_add]
  rw [show n+(B*q+B*q)=B*(n/B)+B*q+B*q+n%B by omega,eq]

end Delay
