import Budget

namespace Hidden
open PureGame
open Counter

/- For the first carry-sensitive probe in the counter, every alternative
   representation must actually use the delayed step. -/
def span (n : Nat) := 384*n + 62

theorem at_loss {n : Nat} (hn : 2 ≤ n) (t j : Nat) (hj : j < 192) :
    losses n (192*t+j) ↔ row n t j = true := by
  unfold losses
  rw [actual hn]
  change pattern n (q*t+j) = true ↔ _
  rw [at_col n t j hj]

theorem anchor_at {n i : Nat} (hn : 2 ≤ n) (h : i%192 ∈ anchors) : losses n i := by
  unfold losses
  rw [actual hn]
  exact (fields hn (i/192)).2.2.2.2.2.1 _ h

theorem probe {n : Nat} (hn : 2 ≤ n) :
    ¬ losses n (192*n+61) ∧ losses n (192*(n+1)+61) ∧
    losses n (192*(2*n)+61) := by
  have p (t : Nat) : losses n (192*(n+t)+61) ↔ bit n t = false := by
    rw [at_loss hn _ _ (by decide)]
    change (!old n (n+t)) = true ↔ _
    simp [old,lag]
  have e0 : bit n 0 = true := by
    rw [(serial_eq hn 0).1]
    simp [old,lag,cin,pulse,show ¬ n ≤ 0 by omega]
  have e1 : bit n 1 = false := by
    have h : carry n 0 = false := by
      rw [(serial_eq hn 0).2]
      simp [old,lag,show ¬ n ≤ 0 by omega]
    rw [(serial_eq hn 1).1]
    simp [old,lag,cin,pulse,Nat.not_dvd_of_pos_of_lt (show 0 < 1 by decide) (show 1 < n by omega),
          show ¬ n ≤ 1 by omega,h]
  have en : bit n n = false := by
    rw [(serial_eq hn n).1]
    simp [old,lag,e0,cin,pulse]
  exact ⟨fun h => Bool.noConfusion (e0.symm.trans ((p 0).mp h)),
    (p 1).mpr e1, by rw [show 2*n=n+n by omega]; exact (p n).mpr en⟩

theorem possible {n j : Nat} (hn : 2 ≤ n) (hj : j < 192*n+61) (h : losses n j) :
    j%192 ∈ anchors ∨ j%192 = 27 ∨ j%192 = 35 ∨ j%192 = 61 ∨
    j%192 = 115 ∨ j%192 = 173 ∨ j = 43 ∨ j = 192*n+43 ∨ j = 181 := by
  let t := j/192
  let r := j%192
  have hr : r < 192 := by unfold r; omega
  have eq : j = 192*t+r := (Nat.div_add_mod j 192).symm
  have hv : row n t r = true := (at_loss hn t r hr).mp (by rwa [← eq])
  have liveR := (fields hn t).2.2.2.2.2.2 r hr hv
  have cert : ∀ i : Fin 192, live i.val = true →
      i.val ∈ anchors ∨ i.val = 27 ∨ i.val = 35 ∨ i.val = 61 ∨
      i.val = 115 ∨ i.val = 173 ∨ i.val = 43 ∨ i.val = 181 ∨ i.val = 69 ∨ i.val = 179 := by
    decide +kernel
  change r ∈ anchors ∨ r = 27 ∨ r = 35 ∨ r = 61 ∨ r = 115 ∨ r = 173 ∨ _
  have u : r ∈ anchors ∨ r = 27 ∨ r = 35 ∨ r = 61 ∨ r = 115 ∨ r = 173 ∨
      r = 43 ∨ r = 181 ∨ r = 69 ∨ r = 179 := cert ⟨r,hr⟩ liveR
  have old0 (k : Nat) (hk : k < n) : old n k = false := by simp [old,lag,Nat.not_le.mpr hk]
  have pulses (p : pulse n t = true) : t = 0 ∨ t = n := by
    have dv := (pulse_spec n t).mp p
    by_cases h0 : t = 0
    · exact Or.inl h0
    · have := Nat.le_of_dvd (show 0 < t by omega) dv
      omega
  rcases u with u|u|u|u|u|u|u|u|u|u
  · exact Or.inl u
  all_goals try omega
  · rw [u] at hv
    have p := pulses hv
    omega
  · have lt : t < n := by omega
    rw [u] at hv
    have b : bit n t = true := (fields hn t).2.2.2.1.symm.trans hv
    have no : lag (carry n) 1 t = false := by
      unfold lag
      split
      · rw [(serial_eq hn _).2,old0 _ (by omega)]
        rfl
      · rfl
    rw [(serial_eq hn t).1,old0 t lt,cin,no] at b
    have p := pulses (by simpa using b)
    omega
  · rw [u] at hv
    change (old n t && !cin n t) = true at hv
    rw [old0 t (by omega)] at hv
    exact Bool.noConfusion hv
  · rw [u] at hv
    change (old n t && cin n t) = true at hv
    rw [old0 t (by omega)] at hv
    exact Bool.noConfusion hv

theorem pulse_echo {n : Nat} (hn : 2 ≤ n) : losses n (192*n+43) :=
  (at_loss hn n _ (by decide)).mpr ((fields hn n).2.1.trans ((pulse_spec _ _).mpr (Nat.dvd_refl _)))

theorem required {n : Nat} (hn : 2 ≤ n) {P : Nat → Prop} {U : Nat → Prop}
    (pos : Positive U) (hp : IsLoss U P)
    (eq : ∀ i, i < span n → (P i ↔ losses n i)) : U (extra n) := by
  obtain ⟨w,a,b⟩ := probe hn
  unfold span at eq
  have hit : PureGame.Hit U P (192*n+61) := by
    apply Classical.byContradiction
    exact fun neg => w ((eq _ (by omega)).mp ((hp _).mpr neg))
  obtain ⟨s,hs,le,pj⟩ := hit
  have ps := pos s hs
  let j := 192*n+61-s
  have e : j+s=192*n+61 := by unfold j; omega
  have h : losses n j := (eq _ (by omega)).mp pj
  have deny (x : Nat) (lo : x+s < 384*n+62) (p : losses n x) (p' : losses n (x+s)) : False :=
    (hp _).mp ((eq _ lo).mpr p') ⟨s,hs,by omega,by rw [Nat.add_sub_cancel]; exact (eq _ (by omega)).mpr p⟩
  have pair (x y : Nat) (ax : x ∈ anchors) (ay : y ∈ anchors) (xlt : x < 192)
      (con : (x+s)%192=y) : False := by
    apply deny x (by omega) (anchor_at hn (by rwa [Nat.mod_eq_of_lt xlt]))
    exact anchor_at hn (by rwa [con])
  rcases possible hn (show j < 192*n+61 by omega) h with u|u|u|u|u|u|u|u|u
  · apply False.elim
    apply deny (j+192) (by omega) (anchor_at hn (by rwa [Nat.add_mod_right]))
    rwa [show j+192+s=192*(n+1)+61 by omega]
  · exact False.elim (pair 13 47 (by decide) (by decide) (by decide) (by omega))
  · exact False.elim (pair 57 83 (by decide) (by decide) (by decide) (by omega))
  · exact False.elim (pair 0 0 (by decide) (by decide) (by decide) (by omega))
  · exact False.elim (pair 57 3 (by decide) (by decide) (by decide) (by omega))
  · exact False.elim (pair 3 83 (by decide) (by decide) (by decide) (by omega))
  · apply False.elim
    apply deny (192*n+43) (by omega) (pulse_echo hn)
    rwa [show 192*n+43+s=192*(2*n)+61 by omega]
  · have z : losses n 43 := (at_loss hn 0 43 (by decide)).mpr
      ((fields hn 0).2.1.trans ((pulse_spec _ _).mpr (Nat.dvd_zero _)))
    have y : losses n 61 := by
      apply (at_loss hn 0 61 (by decide)).mpr
      change (!old n 0) = true
      simp [old,lag,show ¬ n ≤ 0 by omega]
    exact False.elim (deny 43 (by omega) z (by rwa [show 43+s=61 by omega]))
  · rwa [show extra n=s by unfold extra q offset; omega]

theorem mandatory {n : Nat} (hn : 2 ≤ n) {S : List Nat} {g : Nat → Nat}
    (hg : IsSG (memOf S) g)
    (eq : ∀ i, i < 13*(span n+1) → g i = values n i) : 2496*n-1564 ∈ S := by
  have ht := starts hn
  have h : Matches (source n) (losses n) g (span n) := eq
  have hp : IsLoss (source n) (losses n) := Hidden.plays ht.1
  obtain ⟨pos,_,agree,_⟩ := unpack_spec ht (two n) hp hg h (by unfold span; omega)
  have need := required hn pos (Hidden.plays pos) agree
  obtain ⟨_,a|a⟩ := channels.mp need
  · rwa [show 2496*n-1564=13*extra n-4 by unfold extra q offset; omega]
  · have h0 : losses n 0 := zero ht.1
    have hx : ¬ losses n (extra n+1) := by
      intro he
      unfold losses at he
      rw [actual hn] at he
      have live' := (fields hn ((extra n+1)/q)).2.2.2.2.2.2 _ (Nat.mod_lt _ (by decide)) he
      rw [show (extra n+1)%q=73 by unfold extra q offset; omega] at live'
      exact Bool.noConfusion live'
    have ne := unequal hg (i:=13*(0+1)+12) (j:=13*(extra n+1+1)+10) a (by omega)
    have lt : extra n+1 < span n := by unfold extra q offset span; omega
    have z := prefix_cell ht (two n) hp h (show 0 < span n by omega) 12 (by decide)
    have y := prefix_cell ht (two n) hp h lt 10 (by decide)
    rw [z,y,digit,ite_eq_left h0,digit,ite_eq_right hx] at ne
    exact False.elim (ne rfl)

end Hidden
