import Template
import PureGame.Basic

/- A multi-offset extension of R16.Test.  The image of the source move 1
   can also supply low values strictly inside the current block. -/
namespace Ports
open R16
def moves (B : Nat) (F ds : List Nat) (T : Rule) (s : Nat) :=
  s ∈ F ∨ ∃ t, T t ∧ ∃ D ∈ ds, s=B*t-D

/-- These tests only quantify over one or two finite rows. -/
structure Test (B H : Nat) (F ds : List Nat) (w : Table) : Prop where
  width : 0 < B
  offset : ∀ D ∈ ds, D < B
  small : ∀ s ∈ F, 0 < s ∧ s < 2*B
  bound : ∀ x : Bool, ∀ r : Fin B, w x r.val ≤ H
  fixed : ∀ x : Bool, ∀ r : Fin B, ∀ s ∈ F,
    (s ≤ r.val → w x (r.val-s) ≠ w x r.val) ∧
    (r.val < s → s ≤ B+r.val → ∀ y : Bool, (x=true → y=false) →
      w y (B+r.val-s) ≠ w x r.val) ∧
    (B+r.val < s → ∀ y : Bool, w y (2*B+r.val-s) ≠ w x r.val)
  shifted : ∀ D ∈ ds, ∀ x y : Bool, ∀ r : Fin B,
    (r.val+D < B → (x=true → y=false) → w y (r.val+D) ≠ w x r.val) ∧
    (B ≤ r.val+D → w y (r.val+D-B) ≠ w x r.val)
  lower : ∀ x : Bool, ∀ r : Fin B, ∀ v : Fin H, v.val < w x r.val →
    (∃ s ∈ F, s ≤ r.val ∧ w x (r.val-s) = v.val) ∨
    (∃ D ∈ ds, B-D ≤ r.val ∧ w x (r.val-(B-D)) = v.val) ∨
    (x=false ∧ ∃ D ∈ ds, r.val+D < B ∧ w true (r.val+D) = v.val) ∨
    (x=false ∧ ∀ y : Bool, ∃ s ∈ F ++ ds.map (fun D => B-D), r.val < s ∧ s ≤ B+r.val ∧ w y (B+r.val-s)=v.val)

variable {B H : Nat} {w : Table} {F ds : List Nat} {T : Rule} {p : Bits}

theorem valid (c : Test B H F ds w) (ht : Pos T) :
    Pos (moves B F ds T) := by
  rintro s (h|⟨t,h,D,mD,rfl⟩)
  · exact (c.small s h).1
  · have := Nat.le_mul_of_pos_right B (ht _ h)
    have := c.offset D mD
    omega

theorem value_bound (c : Test B H F ds w) (p : Bits) (n : Nat) :
    encode B w p n ≤ H := c.bound _ ⟨_,Nat.mod_lt n c.width⟩

theorem certify (c : Test B H F ds w) (ht : Pos T) (one : T 1) (hp : Out T p) :
    SG (moves B F ds T) (encode B w p) := by
  have hb := c.width
  have cell := @enc_cell B w p hb
  intro n
  rw [← coverIdx B n]
  generalize n/B=i
  have hr := Nat.mod_lt n hb
  generalize n%B=r at hr ⊢
  rw [cell _ _ hr]
  constructor
  · rintro ⟨s,j,hs,eq,ge⟩
    rcases hs with h|⟨t,h,D,mD,rfl⟩
    · have sm := (c.small s h).2
      have hx := c.fixed (p i) ⟨r,hr⟩ s h
      change (s ≤ r → _) ∧ (r < s → s ≤ B+r → _) ∧ (B+r < s → _) at hx
      by_cases e : s ≤ r
      · rw [show j=B*i+(r-s) by omega,cell _ _ (by omega)] at ge
        exact hx.1 e ge
      · cases i with
        | zero => simp at eq; omega
        | succ a =>
          rw [Nat.mul_succ] at eq
          by_cases prev : s≤B+r
          · rw [show j=B*a+(B+r-s) by omega,cell _ _ (by omega)] at ge
            apply hx.2.1 (by omega) prev (p a) _ ge
            intro hcur
            cases epa : p a with
            | false => rfl
            | true => exact ((hp _).mp hcur ⟨1,a,one,by omega,epa⟩).elim
          · cases a with
            | zero => simp at eq; omega
            | succ l =>
              rw [Nat.mul_succ] at eq
              rw [show j=B*l+(2*B+r-s) by omega,cell _ _ (by omega)] at ge
              exact hx.2.2 (by omega) (p l) ge
    · have hd := c.offset D mD
      have big := Nat.le_mul_of_pos_right B (ht _ h)
      by_cases e : r+D < B
      · have ti : t ≤ i := by
          apply Nat.le_of_not_lt
          intro f
          have m := Nat.mul_le_mul_left B f
          rw [Nat.mul_succ] at m
          omega
        have tt : B*t+B*(i-t)=B*i := by rw [← Nat.mul_add, Nat.add_sub_of_le ti]
        rw [show j=B*(i-t)+(r+D) by omega,cell _ _ e] at ge
        apply (c.shifted D mD (p i) (p (i-t)) ⟨r,hr⟩).1 e _ ge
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
        exact (c.shifted D mD (p i) (p (i+1-t)) ⟨r,hr⟩).2 (Nat.le_of_not_lt e) ge
  · intro v hv
    have lim : w (p i) r ≤ H := c.bound _ ⟨r,hr⟩
    rcases c.lower (p i) ⟨r,hr⟩ ⟨v,by omega⟩ hv with
      ⟨s,hs,le,wit⟩|⟨D,mD,le,wit⟩|⟨hn,D,mD,le,wit⟩|⟨hn,prev⟩
    · change s ≤ r at le
      refine ⟨s,B*i+(r-s),Or.inl hs,by omega,?_⟩
      rw [cell _ _ (by omega)]
      exact wit
    · change B-D ≤ r at le
      refine ⟨B-D,B*i+(r-(B-D)),Or.inr ⟨1,one,D,mD,by rw [Nat.mul_one]⟩,by omega,?_⟩
      rw [cell _ _ (by omega)]
      exact wit
    · change r+D < B at le
      have hd := c.offset D mD
      obtain ⟨t,j,h,e,vj⟩ := witness hp hn
      have big := Nat.le_mul_of_pos_right B (ht _ h)
      have eq : B*t+B*j=B*i := by rw [← Nat.mul_add,e]
      refine ⟨B*t-D,B*j+(r+D),Or.inr ⟨t,h,D,mD,rfl⟩,by omega,?_⟩
      rw [cell _ _ le,vj]
      exact wit
    · cases i with
      | zero =>
        obtain ⟨t,j,h,e,_⟩ := witness hp hn
        have := ht _ h
        omega
      | succ a =>
        obtain ⟨s,hs,lt,le,wit⟩ := prev (p a)
        change r<s at lt
        change s≤B+r at le
        have legal : moves B F ds T s := by
          rcases List.mem_append.mp hs with hs|hs
          · exact .inl hs
          obtain ⟨D,hd,rfl⟩ := List.mem_map.mp hs
          exact .inr ⟨1,one,D,hd,by rw [Nat.mul_one]⟩
        refine ⟨s,B*a+(B+r-s),legal,by rw [Nat.mul_succ];omega,?_⟩
        rw [cell _ _ (by omega)]
        exact wit

theorem bridge (c : Test B H F ds w) (ht : Pos T) (one : T 1) (hp : Out T p) :
    PureGame.IsSG (moves B F ds T) (encode B w p) := by
  have sg := certify c ht one hp
  intro n
  constructor
  · intro s h le val
    exact (sg n).1 ⟨s,n-s,h,by omega,val⟩
  · intro v hv
    obtain ⟨s,j,h,idx,eq⟩ := (sg n).2 v hv
    exact ⟨s,h,by omega,by rwa [show n-s=j by omega]⟩

/-- e is the last informative position. The final u cells are independent
    of the input bit. No positivity of the first cut is assumed. -/
theorem shifted_cut {e u} (eq : e+1+u=B)
    (last : ∀ x y, w x e=w y e → x=y)
    (rest : ∀ x y, ∀ j : Fin B, e<j.val → w x j.val=w y j.val)
    (p : Bits) (q N : Nat) :
    Rep (encode B w p) (B*q) N ↔ Rep p q ((N+u)/B) := by
  have hb : 0<B := by omega
  have cell := @enc_cell B w p hb
  constructor
  · rintro ⟨h,a⟩
    refine ⟨Nat.pos_of_mul_pos_left h,?_⟩
    intro i hi
    have lo := Nat.mul_le_mul_left B hi
    have cutN := coverIdx B (N+u)
    have sm := Nat.mod_lt (N+u) hb
    have k := a (B*i+e) (by omega)
    rw [show B*i+e+B*q=B*(i+q)+e by rw [Nat.mul_add];omega,
      cell _ _ (by omega), cell _ _ (by omega)] at k
    exact last _ _ k
  · rintro ⟨h,a⟩
    refine ⟨Nat.mul_pos hb h,?_⟩
    intro n hn
    unfold encode
    rw [Nat.add_mul_div_left _ _ hb,Nat.add_mul_mod_self_left]
    by_cases t : e < n%B
    · exact rest _ _ ⟨n%B,Nat.mod_lt n hb⟩ t
    have le : (N+u)/B ≤ n/B := by
      have aux := coverIdx B n
      have key : N+u < (n/B+1)*B := by rw [Nat.mul_comm,Nat.mul_succ];omega
      exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hb).mpr key)
    rw [a _ le]

/-- Once the period preserves the 13-column phase, three (possibly repeated) observations
    in a block force alignment, even when the second wraps around. -/
theorem sync {a b c : Nat} (hb : 0<B) (ha : a<B) (hb' : b<B) (hc : c<B) (div : 13 ∣ B)
    (mark : ∀ r : Fin B, r.val%13=0 → ∀ x y z : Bool,
      w x a=(if r.val+a<B then w y (r.val+a) else w z (r.val+a-B)) →
      w x b=(if r.val+b<B then w y (r.val+b) else w z (r.val+b-B)) →
      w x c=(if r.val+c<B then w y (r.val+c) else w z (r.val+c-B)) → r.val=0)
    (p : Bits) {d N} (rep : Rep (encode B w p) d N) (hd : 13 ∣ d) : B ∣ d := by
  have e (i : Nat) (hi : i<B) :
      w (p N) i = if d%B+i<B then w (p (N+d/B)) (d%B+i)
        else w (p (N+d/B+1)) (d%B+i-B) := by
    have k := rep.2 (B*N+i) (Nat.le_trans (Nat.le_mul_of_pos_left _ hb) (by omega))
    have x := coverIdx B d
    have sm := Nat.mod_lt d hb
    rw [enc_cell hb _ _ hi] at k
    split
    · rw [show B*N+i+d=B*(N+d/B)+(d%B+i) by rw [Nat.mul_add];omega,
        enc_cell hb _ _ (by omega)] at k
      exact k.symm
    · rw [show B*N+i+d=B*(N+d/B+1)+(d%B+i-B) by rw [Nat.mul_succ,Nat.mul_add];omega,
        enc_cell hb _ _ (by omega)] at k
      exact k.symm
  have mod : d%B%13=0 := by rw [Nat.mod_mod_of_dvd d div]; exact Nat.mod_eq_zero_of_dvd hd
  exact Nat.dvd_of_mod_eq_zero (mark ⟨_,Nat.mod_lt d hb⟩ mod _ _ _ (e a ha) (e b hb') (e c hc))

end Ports
