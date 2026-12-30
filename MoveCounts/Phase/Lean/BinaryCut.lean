import Ports

/-! Synchronization using only the last informative coordinate.
    No dependence on a zero pattern, on the block size, or on game rules. -/
namespace BinaryCut
open R16
variable {B e u d N : Nat} {p : Bits} {w : Table}

private theorem first (h : ∀ x y, w x e = w y e → x=y) :
    ∃ a, a ≤ e ∧ (∀ x y, w x a=w y a → x=y) ∧
      ∀ r, r<a → ∀ x y, w x r=w y r := by
  induction e using Nat.strongRecOn with
  | ind e ih =>
    by_cases small : ∃ a, a<e ∧ w false a ≠ w true a
    · obtain ⟨a,ha,ne⟩ := small
      obtain ⟨b,le,x,y⟩ := ih a ha (by
        intro i j eq
        cases i <;> cases j
        · rfl
        · exact (ne eq).elim
        · exact (ne eq.symm).elim
        · rfl)
      exact ⟨b,by omega,x,y⟩
    refine ⟨e,Nat.le_refl _,h,?_⟩
    intro r hr x y
    have eq : w false r=w true r := by
      exact Classical.byContradiction (fun ne => small ⟨r,hr,ne⟩)
    cases x <;> cases y <;> simp [eq]

private theorem overlap : ∀ a b c i j k l : Bool,
    (i=j → a=b) → (i=k → a=c) → (j=k → b=c) →
    (j=k → a=b) → (j=l → a=c) → (k=l → b=c) → a=c := by
  decide +kernel

/-- Any unaligned period already imposes a two-shift on the input
    beyond the same block index N. -/
theorem obstruction (eq : e+1+u=B)
    (last : ∀ x y, w x e=w y e → x=y)
    (rest : ∀ x y, ∀ j : Fin B, e<j.val → w x j.val=w y j.val)
    (hd : Rep (encode B w p) d N) (mis : ¬ B ∣ d) : Rep p 2 N := by
  have hb : 0<B := by omega
  have dn := coverIdx B d
  have sm := Nat.mod_lt d hb
  have pos : 0 < d%B := Nat.pos_of_ne_zero (fun h => mis (Nat.dvd_of_mod_eq_zero h))
  obtain ⟨a,ha,read,early⟩ := first last
  have left (i j : Nat) (hi : N ≤ i) (hj : N ≤ j)
      (same : p (i+d/B) = p (j+d/B)) : p i = p j := by
    apply read
    have atA (k : Nat) (hk : N≤k) :
        w (p k) a = if d%B+a<B then w (p (k+d/B)) (d%B+a)
                    else w (p (k+d/B+1)) (d%B+a-B) := by
      have h := hd.2 (B*k+a) (Nat.le_trans (Nat.le_trans hk (Nat.le_mul_of_pos_left k hb)) (by omega))
      rw [enc_cell hb _ _ (by omega)] at h
      split
      · rw [show B*k+a+d=B*(k+d/B)+(d%B+a) by rw [Nat.mul_add]; omega,
          enc_cell hb _ _ (by omega)] at h
        exact h.symm
      · rw [show B*k+a+d=B*(k+d/B+1)+(d%B+a-B) by rw [Nat.mul_succ,Nat.mul_add]; omega,
          enc_cell hb _ _ (by omega)] at h
        exact h.symm
    rw [atA i hi,atA j hj]
    split
    · rw [same]
    · exact early _ (by omega) _ _
  have right (i j : Nat) (hi : N ≤ i) (hj : N ≤ j)
      (same : p (i+d/B+1) = p (j+d/B+1)) : p i = p j := by
    apply last
    have atE (k : Nat) (hk : N≤k) :
        w (p k) e = if d%B+e<B then w (p (k+d/B)) (d%B+e)
                    else w (p (k+d/B+1)) (d%B+e-B) := by
      have h := hd.2 (B*k+e) (Nat.le_trans (Nat.le_trans hk (Nat.le_mul_of_pos_left k hb)) (by omega))
      rw [enc_cell hb _ _ (by omega)] at h
      split
      · rw [show B*k+e+d=B*(k+d/B)+(d%B+e) by rw [Nat.mul_add]; omega,
          enc_cell hb _ _ (by omega)] at h
        exact h.symm
      · rw [show B*k+e+d=B*(k+d/B+1)+(d%B+e-B) by rw [Nat.mul_succ,Nat.mul_add]; omega,
          enc_cell hb _ _ (by omega)] at h
        exact h.symm
    rw [atE i hi,atE j hj]
    split
    · exact rest _ _ ⟨_,by omega⟩ (by dsimp; omega)
    · rw [same]
  refine ⟨by decide,?_⟩
  intro i hi
  have h1 : N ≤ i+1 := by omega
  have h2 : N ≤ i+2 := by omega
  symm
  apply overlap _ (p (i+1)) _ (p (i+d/B)) (p (i+d/B+1)) (p (i+d/B+2)) (p (i+d/B+3))
  · intro rel
    apply left _ _ hi h1
    rw [Nat.add_right_comm i]
    exact rel
  · intro rel
    apply left _ _ hi h2
    rw [Nat.add_right_comm i]
    exact rel
  · intro rel
    apply left _ _ h1 h2
    rw [Nat.add_right_comm i 1,Nat.add_right_comm i 2]
    exact rel
  · intro rel
    apply right _ _ hi h1
    rw [Nat.add_right_comm i 1]
    exact rel
  · intro rel
    apply right _ _ hi h2
    rw [Nat.add_right_comm i 2]
    exact rel
  · intro rel
    apply right _ _ h1 h2
    rw [Nat.add_right_comm i 1,Nat.add_right_comm i 2]
    exact rel

theorem earlier {f : Nat → Nat} {r a : Nat} (h : Rep f d N) (g : Rep f r a) :
    Rep f r N := by
  have many (i : Nat) (hi : N≤i) (k : Nat) : f (i+d*k)=f i := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ,←Nat.add_assoc,h.2 _ (by omega),ih]
  refine ⟨g.1,?_⟩
  intro i hi
  have lo := Nat.le_mul_of_pos_left a h.1
  rw [← many (i+r) (by omega) a, Nat.add_right_comm, g.2 _ (by omega),many i hi]

theorem dichotomy (eq : e+1+u=B)
    (last : ∀ x y, w x e=w y e → x=y)
    (rest : ∀ x y, ∀ j : Fin B, e<j.val → w x j.val=w y j.val)
    (hd : Rep (encode B w p) d N) :
    B ∣ d ∨ Rep p 2 ((N+u)/B) := by
  by_cases ok : B ∣ d
  · exact .inl ok
  have h := obstruction eq last rest hd ok
  have tail : Rep (encode B w p) (B*2) (B*N) := by
    apply (Ports.shifted_cut eq last rest p 2 (B*N)).mpr
    have hb : 0<B := by omega
    rw [Nat.add_comm (B*N),Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt (by omega), Nat.zero_add]
    exact h
  exact .inr ((Ports.shifted_cut eq last rest p 2 N).mp (earlier hd tail))

theorem transfer (eq : e+1+u=B)
    (last : ∀ x y, w x e=w y e → x=y)
    (rest : ∀ x y, ∀ j : Fin B, e<j.val → w x j.val=w y j.val)
    (non : ¬ Rep p 2 ((N+u)/B)) :
    Rep (encode B w p) d N ↔ ∃ q, d=B*q ∧ Rep p q ((N+u)/B) := by
  constructor
  · intro h
    obtain ⟨q,rfl⟩ := (dichotomy eq last rest h).resolve_right non
    exact ⟨q,rfl,(Ports.shifted_cut eq last rest p q N).mp h⟩
  · rintro ⟨q,rfl,h⟩
    exact (Ports.shifted_cut eq last rest p q N).mpr h

/-- The exception can occur even with two distinct codewords. -/
theorem exception :
    let f : Bits := fun i => decide (i%2=0)
    let w : Table := fun x r => if x then r%2 else (r+1)%2
    w true 2 ≠ w false 2 ∧ Rep (encode 3 w f) 2 0 ∧ ¬ 3 ∣ 2 := by
  dsimp
  refine ⟨by decide,⟨by decide,?_⟩,by decide⟩
  intro i _
  unfold encode
  simp only [decide_eq_true_eq]
  split <;> split <;> omega

end BinaryCut
