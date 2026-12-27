import Bridge

namespace Hidden
open PureGame
open scoped Classical

/-- The five compulsory moves are outside the two channels. -/
def keep (s : Nat) : Bool := decide (s % 13 = 9 ∨ (s % 13 = 11 ∧ 11 < s))
def readMove (s : Nat) := (s+4)/13 - (if s % 13 = 11 then 1 else 0)
def unpack (S : List Nat) := (S.filter keep).map readMove

theorem channels {S : List Nat} {t : Nat} :
    t ∈ unpack S ↔ 0 < t ∧ (13*t-4 ∈ S ∨ 13*t+11 ∈ S) := by
  rw [unpack,List.mem_map]
  constructor
  · rintro ⟨s,h,e⟩
    obtain ⟨hs,h⟩ := List.mem_filter.mp h
    unfold keep at h
    have := of_decide_eq_true h
    unfold readMove at e
    split at e
    · exact ⟨by omega,Or.inr (by rwa [show 13*t+11=s by omega])⟩
    · exact ⟨by omega,Or.inl (by rwa [show 13*t-4=s by omega])⟩
  · rintro ⟨ht,h|h⟩
    · refine ⟨_, List.mem_filter.mpr ⟨h,?_⟩,?_⟩
      · unfold keep; apply decide_eq_true; omega
      · unfold readMove; split <;> omega
    · refine ⟨_, List.mem_filter.mpr ⟨h,?_⟩,?_⟩
      · unfold keep; apply decide_eq_true; omega
      · unfold readMove; split <;> omega

theorem split_count (S : List Nat) :
    (S.filter keep).length + (S.filter (fun s => !(keep s))).length = S.length := by
  induction S with
  | nil => rfl
  | cons s S ih =>
    cases h : keep s <;> simp [List.filter,h] <;> omega

def front (i : Nat) := word (i/13) (i%13)

theorem overhead {S : List Nat} {g : Nat → Nat} (hg : IsSG (memOf S) g)
    (eq : ∀ i, i < 26 → g i = front i) :
    short ⊆ S ∧ (unpack S).length + 5 ≤ S.length := by
  have cert : ∀ d ∈ short, ∃ k : Fin 13, 0 < front k.val ∧
      ∀ s : Fin 13, s.val ≤ k.val → front (k.val-s.val) = 0 →
      (∀ j : Fin 13, front j.val ≠ front (j.val+s.val)) → s.val = d := by
    decide +kernel
  have sub : short ⊆ S := by
    intro d hd
    obtain ⟨⟨k,hk⟩,pos,unique⟩ := cert d hd
    change 0 < front k at pos
    rw [← eq _ (by omega)] at pos
    obtain ⟨s,hs,le,e⟩ := (hg k).2 0 pos
    rw [eq _ (by omega)] at e
    have same : s = d := by
      apply unique ⟨s,by omega⟩ le e
      rintro ⟨j,hj⟩
      change front j ≠ front (j+s)
      rw [← eq _ (by omega),← eq _ (by omega)]
      have safe := (hg (j+s)).1 s hs (by omega)
      rwa [Nat.add_sub_cancel] at safe
    exact same ▸ hs
  have c : ∀ d ∈ short, keep d = false := by decide +kernel
  have sep : short ⊆ S.filter (fun s => !(keep s)) := by
    intro d hd
    exact List.mem_filter.mpr ⟨sub hd,by simp [c d hd]⟩
  have bound := (show short.Nodup by decide +kernel).length_le_of_subset sep
  change 5 ≤ _ at bound
  refine ⟨sub,?_⟩
  rw [unpack,List.length_map]
  have := split_count S
  omega

variable {T P : Nat → Prop} {S : List Nat} {g : Nat → Nat} {L : Nat}

/-- Only a finite initial segment is assumed. -/
def Matches (T P : Nat → Prop) (g : Nat → Nat) (L : Nat) :=
  ∀ i, i < 13*(L+1) → g i = game T P 1 i

theorem prefix_cell (ht : Starts T 1) (h2 : T 2) (hp : IsLoss T P)
    (eq : Matches T P g L) {i} (hi : i < L) (r : Nat) (hr : r < 13) :
    g (13*(i+1)+r) = word (digit P i) r := by
  rw [eq _ (by omega),bit_cell ht h2 hp _ _ hr]

theorem initial_row (ht : Starts T 1) (eq : Matches T P g L) {r} (hr : r < 13) :
    g r = word 0 r := by
  rw [eq _ (by omega),game,show r/13=0 by omega, Nat.mod_eq_of_lt hr,before ht (by decide)]

theorem initial_pair (ht : Starts T 1) (h2 : T 2) (hp : IsLoss T P)
    (eq : Matches T P g L) (hL : 0 < L) {i} (hi : i < 26) : g i = front i := by
  have z : P 0 := first_loss ht hp (by decide)
  by_cases lo : i < 13
  · rw [initial_row ht eq lo,front,show i/13=0 by omega,Nat.mod_eq_of_lt lo]
  · have b := prefix_cell ht h2 hp eq hL (i%13) (by omega)
    rw [show 13*(0+1)+i%13=i by omega, digit,ite_eq_left z] at b
    rwa [front,show i/13=1 by omega]

theorem adjacent (ht : Starts T 1) (hp : IsLoss T P) {i} (hi : P i) :
    ¬ blue P 1 i := by
  rintro ⟨le,e⟩
  exact (hp _).mp hi ⟨1,ht.2.1,le,e⟩

theorem nonblue_ten (ht : Starts T 1) (hp : IsLoss T P)
    (eq : Matches T P g L) {i} (hi : i < L) (h : P i) : g (13*i+10) = 3 := by
  rw [eq _ (by omega),cell _ _ _ _ _ (by decide),state,ite_eq_right (adjacent ht hp h)]
  split <;> rfl

theorem unequal (hg : IsSG (memOf S) g) {s i j} (hs : s ∈ S) (e : i+s=j) :
    g i ≠ g j := by
  have h := (hg j).1 s hs (by omega)
  rwa [show j-s=i by omega] at h

/-- Both channels forbid an edge between source losses. -/
theorem safe (ht : Starts T 1) (h2 : T 2) (hp : IsLoss T P)
    (hg : IsSG (memOf S) g) (eq : Matches T P g L)
    {i} (hi : i < L) (pi : P i) : ¬ Hit (memOf (unpack S)) P i := by
  rintro ⟨t,hs,le,pj⟩
  obtain ⟨pos,h|h⟩ := channels.mp hs
  · have u := unequal hg (i:=13*(i-t+1)+10) (j:=13*(i+1)+6) h (by omega)
    rw [prefix_cell ht h2 hp eq (by omega) _ (by decide),
        prefix_cell ht h2 hp eq hi _ (by decide),digit,ite_eq_left pj,digit,ite_eq_left pi] at u
    exact u rfl
  · have u := unequal hg (i:=13*(i-t)+10) (j:=13*(i+1)+8) h (by omega)
    rw [nonblue_ten ht hp eq (by omega) pj,
        prefix_cell ht h2 hp eq hi _ (by decide),digit,ite_eq_left pi] at u
    exact u rfl

/-- A win in the source forces an option from column 6 to the value 4.
    The only usable targets are a blue 10 or the initial 8. -/
theorem cover (ht : Starts T 1) (h2 : T 2) (hp : IsLoss T P)
    (hg : IsSG (memOf S) g) (eq : Matches T P g L)
    {i} (hi : i < L) (pi : ¬ P i) : Hit (memOf (unpack S)) P i := by
  have p0 : P 0 := first_loss ht hp (by decide)
  have ip : 0 < i := Nat.pos_of_ne_zero (fun h => pi (h.symm ▸ p0))
  have c : g (13*(i+1)+6) = 5 := by
    rw [prefix_cell ht h2 hp eq hi _ (by decide),digit,ite_eq_right pi]
    rfl
  obtain ⟨s,hs,le,h4⟩ := (hg _).2 4 (show 4 < g (13*(i+1)+6) by omega)
  let k := 13*(i+1)+6-s
  have e : k+s = 13*(i+1)+6 := by unfold k; omega
  have bad (h : s%13=0 ∨ s%13=7) : False := by
    have u := unequal hg (i:=0) (j:=s) hs (by omega)
    rw [initial_row ht eq (by decide),eq _ (by omega)] at u
    have z : game T P 1 s = 0 := by
      change (fun n => game T P 1 n = 0) s
      rw [game_zero]
      unfold profile
      omega
    exact u z.symm
  change g k = 4 at h4
  by_cases small : k < 13
  · rw [initial_row ht eq small] at h4
    have v : ∀ r : Fin 13, word 0 r.val = 4 → r.val = 8 ∨ r.val = 12 := by decide +kernel
    have r : k = 8 ∨ k = 12 := v ⟨k,small⟩ h4
    rcases r with r|r
    · refine ⟨i,channels.mpr ⟨ip,Or.inr ?_⟩,Nat.le_refl _,by simpa using p0⟩
      rwa [show 13*i+11=s by omega]
    · exact False.elim (bad (by omega))
  · let j := k/13-1
    have hj : j < L := by unfold j; omega
    have hk : g k = word (digit P j) (k%13) := by
      have u := prefix_cell ht h2 hp eq hj (k%13) (by omega)
      rwa [show 13*(j+1)+k%13=k by unfold j; omega] at u
    rw [hk,digit] at h4
    split at h4
    next pj =>
      have v : ∀ r : Fin 13, word 1 r.val = 4 → r.val = 6 ∨ r.val = 10 := by decide +kernel
      have r : k%13 = 6 ∨ k%13 = 10 := v ⟨_,by omega⟩ h4
      rcases r with r|r
      · exact False.elim (bad (by omega))
      · have lt : j < i := by unfold j; omega
        refine ⟨i-j,channels.mpr ⟨by omega,Or.inl ?_⟩,by omega,by rwa [show i-(i-j)=j by omega]⟩
        rwa [show 13*(i-j)-4=s by unfold j; omega]
    next =>
      have v : ∀ r : Fin 13, word 2 r.val = 4 → r.val = 12 := by decide +kernel
      have r : k%13 = 12 := v ⟨_,by omega⟩ h4
      exact False.elim (bad (by omega))

end Hidden
