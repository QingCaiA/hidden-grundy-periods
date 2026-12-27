import Mandatory

namespace Hidden
open PureGame

/-- The actual joint entry. No parameters other than n and its range.
    The inverse statements quantify over arbitrary finite representations. -/
theorem joint (n : Nat) (hn : 2 ≤ n) :
    let S := family n
    let g := values n
    let p := 2496*n*2^n
    fixed.Nodup ∧ fixed.length = 38 ∧ S = (2496*n-1564)::fixed ∧
    S.Nodup ∧ S.length = 39 ∧ 2496*n-1564 ∈ S ∧
    (∀ s ∈ fixed, s < 2496*n-1564) ∧
    (∀ s ∈ S, 0 < s ∧ s ≤ 2496*n-1564) ∧
    (∀ i, Counter.loss (Counter.moves n) i = true ↔ losing (Counter.source n) i) ∧
    IsSG (memOf S) g ∧ (∀ f, IsSG (memOf S) f → f = g) ∧
    (∀ i, Counter.loss S i = true ↔ g i = 0) ∧
    (fun i => g i = 0) = profile ∧ Pure (fun i => g i = 0) 13 ∧
    Least (fun i => g i = 0) 13 ∧
    (∀ i, g i ≤ 6) ∧ g 34 = 6 ∧
    (∀ i, g (13*(i+1)+6) = 4 ↔ Counter.loss (Counter.moves n) i = true) ∧
    Least g p ∧ (¬ ∃ d, Pure g d) ∧
    (∀ d N, FromAt g d N ↔ 0 < d ∧ p ∣ d ∧ 9 ≤ N) ∧
    (∀ U f, IsSG (memOf U) f → (∀ i, i < 4992*n+819 → f i = g i) → 2496*n-1564 ∈ U) ∧
    (∀ U f, IsSG (memOf U) f → (∀ i, i < 27313 → f i = values 2 i) → 39 ≤ U.length) := by
  obtain ⟨nd,len,mem,lt,bnd⟩ := family_spec hn
  have pos : Positive (memOf (family n)) := fun s h => (bnd s h).1
  have sg := family_sg hn
  have z : (fun i => values n i = 0) = profile :=
    game_zero (Counter.source n) (Counter.losses n) 1
  have vb := Counter.unique pos (Counter.plays pos) (Counter.sg_rules sg)
  refine ⟨fixed_spec.1,fixed_spec.2.1,rfl,nd,len,mem,lt,bnd,bridge (starts hn).1,
    sg,fun _ h => PureGame.unique pos h sg,?_,z,?_,?_,
    game_bound (Counter.source n) (Counter.losses n) 1,attains hn,
    decode (Counter.source n) (Counter.losses n) 1,least_sg hn,no_pure hn,schedule hn,
    ?_,fun _ _ => inverse39⟩
  · intro i
    rw [vb,decide_eq_true_eq]
  · rw [z]; exact pure_profile
  · rw [z]; exact least_profile
  · intro U f hf eq
    exact mandatory hn hf (fun i hi => eq i (by unfold span at hi; omega))

end Hidden
