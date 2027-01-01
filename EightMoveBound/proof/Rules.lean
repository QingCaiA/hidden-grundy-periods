import Std

namespace G13

abbrev Rule := Nat → Prop
abbrev Bits := Nat → Bool
def Pos (S : Rule) := ∀ s, S s → 0 < s
def Hit (T : Rule) (p : Bits) (i : Nat) :=
  ∃ t j, T t ∧ t+j=i ∧ p j = true
def Out (T : Rule) (p : Bits) := ∀ i, p i = true ↔ ¬Hit T p i
def Reach (S : Rule) (g : Nat → Nat) (n v : Nat) :=
  ∃ s j, S s ∧ s+j=n ∧ g j=v
def SG (S : Rule) (g : Nat → Nat) :=
  ∀ n, ¬Reach S g n (g n) ∧ ∀ v, v < g n → Reach S g n v
def Rep {α : Sort u} (f : Nat → α) (d N : Nat) :=
  0 < d ∧ ∀ n, N ≤ n → f (n+d) = f n
def Tail {α : Sort u} (f : Nat → α) (d : Nat) := ∃ N, Rep f d N
def Spec {α : Sort u} (f : Nat → α) (d a : Nat) :=
  ∀ k N, Rep f k N ↔ 0 < k ∧ d ∣ k ∧ a ≤ N

theorem witness {T : Rule} {p : Bits} {i : Nat} (h : Out T p) (hn : p i = false) :
    Hit T p i := by
  apply Classical.byContradiction
  intro h0
  have := (h i).mpr h0
  simp [hn] at this

noncomputable def solve (T : Rule) (i : Nat) : Bool := by
  classical
  exact decide (∀ t : Nat, ∀ _ht : 0 < t, T t → t ≤ i → solve T (i-t) = false)
termination_by i
decreasing_by all_goals omega

theorem solved {T : Rule} (h : Pos T) : Out T (solve T) := by
  intro i
  classical
  rw [solve, decide_eq_true_eq]
  refine ⟨?_,?_⟩
  · rintro e ⟨t,j,ht,rfl,hj⟩
    have he := e t (h t ht) ht (by omega)
    rw [show t+j-t=j by omega,hj] at he
    contradiction
  · intro e t _ ht le
    cases g : solve T (i-t) with
    | false => rfl
    | true => exact (e ⟨t,i-t,ht,by omega,g⟩).elim

theorem prefix_unique {T : Rule} {p q : Bits} {L : Nat} (ht : Pos T)
    (a : ∀ i, i<L → (p i = true ↔ ¬ Hit T p i))
    (b : ∀ i, i<L → (q i = true ↔ ¬ Hit T q i)) :
    ∀ i, i<L → p i = q i := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    have eq : Hit T p i ↔ Hit T q i := by
      constructor <;> rintro ⟨t,j,h,e,w⟩ <;> have := ht _ h
      · exact ⟨t,j,h,e,(ih j (by omega) (by omega)).symm.trans w⟩
      · exact ⟨t,j,h,e,(ih j (by omega) (by omega)).trans w⟩
    have he := (a i hi).trans ((not_congr eq).trans (b i hi).symm)
    cases h1 : p i <;> cases h2 : q i <;> simp_all

theorem avoids {S : Rule} {g : Nat → Nat} (h : SG S g) {s j i : Nat}
    (hs : S s) (e : s+j=i) : g j ≠ g i :=
  fun he => (h i).1 ⟨s,j,hs,e,he⟩

theorem sg_unique {S : Rule} {g h : Nat → Nat} (hs : Pos S)
    (a : SG S g) (b : SG S h) : g = h := by
  funext n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases Nat.lt_trichotomy (g n) (h n) with lt|eq|gt
    · obtain ⟨s,j,ok,e,w⟩ := (b n).2 (g n) lt
      have := hs _ ok
      exact (avoids a ok e ((ih j (by omega)).trans w)).elim
    · exact eq
    · obtain ⟨s,j,ok,e,w⟩ := (a n).2 (h n) gt
      have := hs _ ok
      exact (avoids b ok e ((ih j (by omega)).symm.trans w)).elim

theorem cut {B r : Nat} (hb : 0 < B) (hr : r<B) (i : Nat) :
    (B*i+r)/B=i ∧ (B*i+r)%B=r := by
  rw [Nat.add_comm, Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt hr,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr, Nat.zero_add]
  exact ⟨rfl,rfl⟩

theorem coverIdx (B n : Nat) : B*(n/B)+n%B=n := by
  rw [Nat.add_comm, Nat.mod_add_div]

theorem separated {B : Nat} {p : Nat → Prop} {g : Nat → Nat} {d N : Nat}
    (hb : 0 < B) (hg : ∀ n, g n=0 ↔ p (n%B))
    (rotate : ∀ k : Fin B, k.val ≠ 0 → ∃ r : Fin B, p r.val ∧ ¬p ((r.val+k.val)%B))
    (rep : Rep g d N) : B ∣ d := by
  apply Nat.dvd_of_mod_eq_zero
  apply Classical.byContradiction
  intro h
  obtain ⟨r,x,y⟩ := rotate ⟨d%B,Nat.mod_lt _ hb⟩ h
  have large : N ≤ B*N+r.val := Nat.le_trans (Nat.le_mul_of_pos_left _ hb) (by omega)
  have e := rep.2 _ large
  have z : g (B*N+r.val) = 0 := (hg _).mpr (by rw [(cut hb r.isLt N).2]; exact x)
  have zz := (hg _).mp (e.trans z)
  rw [Nat.add_mod, (cut hb r.isLt N).2] at zz
  exact y zz

end G13
