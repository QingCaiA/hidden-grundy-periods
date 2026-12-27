import PureGame

/- For sources with moves m and 2m, no finiteness or eventual
   periodicity is required. The threshold is inclusive. -/
namespace Hidden
open PureGame
open scoped Classical

def FromAt {α : Sort u} (f : Nat → α) (p N : Nat) : Prop :=
  0 < p ∧ ∀ i, N ≤ i → f (i+p) = f i

variable {T P : Nat → Prop} {m : Nat}

theorem first_loss (ht : Starts T m) (hp : IsLoss T P) {i} (hi : i < m) : P i := by
  apply (hp i).mpr
  rintro ⟨s,hs,le,_⟩
  have := ht.2.2 _ hs
  omega

theorem before (ht : Starts T m) {i} (hi : i < m) : state T P m i = 0 := by
  have h : ¬ Hit T (fun j => ¬ blue P m j) i := by
    rintro ⟨s,hs,le,_⟩
    have := ht.2.2 _ hs
    omega
  have b : ¬ blue P m i := fun e => Nat.not_le.mpr hi e.1
  rw [state, ite_eq_right b, ite_eq_right h]

noncomputable def digit (P : Nat → Prop) (i : Nat) : Nat := by
  classical
  exact if P i then 1 else 2

theorem after (ht : Starts T m) (h2 : T (2*m)) (hp : IsLoss T P)
    {k} (hk : m ≤ k) : state T P m k = digit P (k-m) := by
  have hit : Hit T (fun j => ¬ blue P m j) k := by
    by_cases b : blue P m (k-m)
    · obtain ⟨le,h⟩ := b
      refine ⟨2*m,h2,by omega,?_⟩
      rintro ⟨le',h'⟩
      exact (hp _).mp h ⟨m,ht.2.1,by omega,by rwa [show k-m-m-m=k-2*m-m by omega]⟩
    · exact ⟨m,ht.2.1,hk,b⟩
  rw [state, ite_eq_left hit, digit]
  simp only [blue,hk,true_and]

theorem cell (T P : Nat → Prop) (m i r : Nat) (hr : r < 13) :
    game T P m (13*i+r) = word (state T P m i) r := by
  unfold game
  rw [show (13*i+r)/13 = i by omega, show (13*i+r)%13 = r by omega]

theorem bit_cell (ht : Starts T m) (h2 : T (2*m)) (hp : IsLoss T P)
    (i r : Nat) (hr : r < 13) :
    game T P m (13*(i+m)+r) = word (digit P i) r := by
  rw [cell _ _ _ _ _ hr, after ht h2 hp (by omega), Nat.add_sub_cancel]

theorem end_bit (ht : Starts T m) (h2 : T (2*m)) (hp : IsLoss T P) (i : Nat) :
    game T P m (13*(i+m)+12) = 3 ↔ P i := by
  rw [bit_cell ht h2 hp _ _ (by decide),digit]
  by_cases h : P i <;> simp [h,word]

theorem last_eight (ht : Starts T m) (h2 : T (2*m)) (hp : IsLoss T P)
    {q} (hq : 0 < q) :
    game T P m (13*(m-1)+8+13*q) ≠ game T P m (13*(m-1)+8) := by
  have hm := ht.1 _ ht.2.1
  rw [show 13*(m-1)+8+13*q = 13*(q-1+m)+8 by omega,
      bit_cell ht h2 hp _ _ (by decide), cell _ _ _ _ _ (by decide),
      before ht (by omega), digit]
  split <;> decide

/-- Complete correspondence of positive periods and admissible cutoffs. -/
theorem cutoff (ht : Starts T m) (h2 : T (2*m)) (hp : IsLoss T P) (p N : Nat) :
    FromAt (game T P m) p N ↔
      ∃ q, p = 13*q ∧ 13*m-4 ≤ N ∧ FromAt P q (N/13-m) := by
  have hm := ht.1 _ ht.2.1
  constructor
  · rintro ⟨pos,e⟩
    obtain ⟨q,rfl,_⟩ := decode_tail (T:=T) (P:=P) (m:=m) (p:=p) ⟨pos,N,e⟩
    refine ⟨q,rfl,?_,by omega,?_⟩
    · apply Nat.le_of_not_gt
      intro h
      exact last_eight ht h2 hp (q:=q) (by omega) (e _ (by omega))
    · intro i hi
      apply propext
      rw [← end_bit ht h2 hp (i+q), ← end_bit ht h2 hp i,
        show 13*(i+q+m)+12 = 13*(i+m)+12+13*q by omega, e _ (by omega)]
  · rintro ⟨q,rfl,lo,hq,e⟩
    refine ⟨by omega,?_⟩
    intro n hn
    unfold game
    rw [show (n+13*q)/13 = n/13+q by omega, show (n+13*q)%13 = n%13 by omega]
    by_cases ge : m ≤ n/13
    · rw [after ht h2 hp (by omega),after ht h2 hp ge,
          show n/13+q-m=n/13-m+q by omega]
      unfold digit
      rw [e _ (by omega)]
    · have hx : ¬ P (q-1) := by
        have w : P (m-1+q) := (e (m-1) (by omega)).mpr (first_loss ht hp (by omega))
        exact fun h => (hp _).mp w ⟨m,ht.2.1,by omega,by rwa [show m-1+q-m=q-1 by omega]⟩
      rw [after ht h2 hp (by omega), before ht (by omega),
          show n/13+q-m=q-1 by omega, digit, ite_eq_right hx]
      have tab : ∀ r : Fin 13, 9 ≤ r.val → word 2 r.val = word 0 r.val := by decide +kernel
      exact tab ⟨n%13,by omega⟩ (by change 9 ≤ n%13; omega)

end Hidden
