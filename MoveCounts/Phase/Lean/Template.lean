import Rules
namespace R16

abbrev Table := Bool → Nat → Nat
def encode (B : Nat) (w : Table) (p : Bits) (n : Nat) : Nat := w (p (n/B)) (n%B)
def moves (B D : Nat) (F : List Nat) (T : Rule) (s : Nat) :=
  s ∈ F ∨ ∃ t, T t ∧ s=B*t-D

/-- These tests only quantify over one or two finite rows. -/
structure Test (B D H : Nat) (F : List Nat) (w : Table) : Prop where
  width : 0 < B
  offset : D < B
  small : ∀ s ∈ F, 0 < s ∧ s < B
  bound : ∀ x : Bool, ∀ r : Fin B, w x r.val ≤ H
  fixed : ∀ x : Bool, ∀ r : Fin B, ∀ s ∈ F,
    (s ≤ r.val → w x (r.val-s) ≠ w x r.val) ∧
    (r.val < s → ∀ y : Bool, w y (B+r.val-s) ≠ w x r.val)
  shifted : ∀ x y : Bool, ∀ r : Fin B,
    (r.val+D < B → (x=true → y=false) → w y (r.val+D) ≠ w x r.val) ∧
    (B ≤ r.val+D → w y (r.val+D-B) ≠ w x r.val)
  lower : ∀ x : Bool, ∀ r : Fin B, ∀ v : Fin H, v.val < w x r.val →
    (∃ s ∈ F, s ≤ r.val ∧ w x (r.val-s) = v.val) ∨
    (x=false ∧ r.val+D < B ∧ w true (r.val+D) = v.val)

variable {B D H : Nat} {w : Table} {F : List Nat} {T : Rule} {p : Bits}

theorem enc_cell (hb : 0 < B) (i r : Nat) (hr : r<B) :
    encode B w p (B*i+r) = w (p i) r := by
  unfold encode
  rw [(cut hb hr i).1, (cut hb hr i).2]

theorem valid (c : Test B D H F w) (ht : Pos T) :
    Pos (moves B D F T) := by
  rintro s (h|⟨t,h,rfl⟩)
  · exact (c.small s h).1
  · have := Nat.le_mul_of_pos_right B (ht _ h)
    have := c.offset
    omega

theorem value_bound (c : Test B D H F w) (p : Bits) (n : Nat) :
    encode B w p n ≤ H := c.bound _ ⟨_,Nat.mod_lt n c.width⟩

theorem certify (c : Test B D H F w) (ht : Pos T) (hp : Out T p) :
    SG (moves B D F T) (encode B w p) := by
  have hb := c.width
  have hd := c.offset
  have cell := @enc_cell B w p hb
  intro n
  rw [← coverIdx B n]
  generalize n/B=i
  have hr := Nat.mod_lt n hb
  generalize n%B=r at hr ⊢
  rw [cell _ _ hr]
  constructor
  · rintro ⟨s,j,hs,eq,ge⟩
    rcases hs with h|⟨t,h,rfl⟩
    · have sm := (c.small s h).2
      have hx := c.fixed (p i) ⟨r,hr⟩ s h
      change (s ≤ r → _) ∧ (r < s → _) at hx
      by_cases e : s ≤ r
      · rw [show j=B*i+(r-s) by omega,cell _ _ (by omega)] at ge
        exact hx.1 e ge
      · cases i with
        | zero => simp at eq; omega
        | succ a =>
          rw [Nat.mul_succ] at eq
          rw [show j=B*a+(B+r-s) by omega,cell _ _ (by omega)] at ge
          exact hx.2 (by omega) (p a) ge
    · have big := Nat.le_mul_of_pos_right B (ht _ h)
      by_cases e : r+D < B
      · have ti : t ≤ i := by
          apply Nat.le_of_not_lt
          intro f
          have m := Nat.mul_le_mul_left B f
          rw [Nat.mul_succ] at m
          omega
        have tt : B*t+B*(i-t)=B*i := by rw [← Nat.mul_add, Nat.add_sub_of_le ti]
        rw [show j=B*(i-t)+(r+D) by omega,cell _ _ e] at ge
        apply (c.shifted (p i) (p (i-t)) ⟨r,hr⟩).1 e _ ge
        intro a
        cases v : p (i-t) with
        | false => rfl
        | true => exact ((hp _).mp a ⟨t,i-t,h,by omega,v⟩).elim
      · have ti : t ≤ i+1 := by
          apply Nat.le_of_not_lt
          intro f
          have m := Nat.mul_le_mul_left B f
          rw [Nat.mul_succ,Nat.mul_succ] at m
          omega
        have tt : B*t+B*(i+1-t)=B*i+B := by
          rw [← Nat.mul_add,Nat.add_sub_of_le ti,Nat.mul_succ]
        rw [show j=B*(i+1-t)+(r+D-B) by omega,cell _ _ (by omega)] at ge
        exact (c.shifted (p i) (p (i+1-t)) ⟨r,hr⟩).2 (Nat.le_of_not_lt e) ge
  · intro v hv
    have lim : w (p i) r ≤ H := c.bound _ ⟨r,hr⟩
    rcases c.lower (p i) ⟨r,hr⟩ ⟨v,by omega⟩ hv with ⟨s,hs,le,wit⟩|⟨hn,le,wit⟩
    · change s ≤ r at le
      refine ⟨s,B*i+(r-s),Or.inl hs,by omega,?_⟩
      rw [cell _ _ (by omega)]
      exact wit
    · change r+D < B at le
      obtain ⟨t,j,h,e,vj⟩ := witness hp hn
      have big := Nat.le_mul_of_pos_right B (ht _ h)
      have eq : B*t+B*j=B*i := by rw [← Nat.mul_add,e]
      refine ⟨B*t-D,B*j+(r+D),Or.inr ⟨t,h,rfl⟩,by omega,?_⟩
      rw [cell _ _ le,vj]
      exact wit

/-- An injective last column recovers the cut even inside an incomplete row. -/
theorem aligned (hb : 0 < B) (last : ∀ x y, w x (B-1)=w y (B-1) → x=y)
    (p : Bits) (q N : Nat) :
    Rep (encode B w p) (B*q) N ↔ Rep p q (N/B) := by
  have cell := @enc_cell B w p hb
  constructor
  · rintro ⟨h,e⟩
    refine ⟨Nat.pos_of_mul_pos_left h,?_⟩
    intro i hi
    have lo := Nat.mul_le_mul_left B hi
    have cutN := coverIdx B N
    have sm := Nat.mod_lt N hb
    have k := e (B*i+(B-1)) (by omega)
    rw [show B*i+(B-1)+B*q=B*(i+q)+(B-1) by rw [Nat.mul_add];omega,
      cell _ _ (by omega), cell _ _ (by omega)] at k
    exact last _ _ k
  · rintro ⟨h,e⟩
    refine ⟨Nat.mul_pos hb h,?_⟩
    intro n hn
    unfold encode
    rw [Nat.add_mul_div_left _ _ hb,Nat.add_mul_mod_self_left,e _ ((Nat.le_div_iff_mul_le hb).mpr (Nat.le_trans (Nat.div_mul_le_self N B) hn))]

end R16
