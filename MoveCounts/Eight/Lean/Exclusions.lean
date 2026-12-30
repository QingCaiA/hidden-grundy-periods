import Reflect

namespace Height13
open PureGame PureGame.Rigidity Delay

def Covered (S : Nat → Prop) (q r : Nat) :=
  ∀ s, S s → s%13=r → Mirror S q s

theorem paired4 {S g p a q M} (hs : Positive S) (sg : IsSG S g)
    (pos : 0<p) (tail : From g p a) (bound : ∀ s, S s → s≤M)
    (pref : Prefix S choice4) (safe : Avoids S [0,1,3,4,9,10,12])
    (hq : 0<q) (mod : q%13=0)
    (side : Covered S q 6 ∨ Covered S q 7) :
    From g q a := by
  have b := base4 pref safe
  have hw := word_of_prefix hs sg pref verify4
  have tab := palette (by decide) hs sg hw b.1 b.2 test4
  have fixed (n) (x : n%13≠5) (y : n%13≠12) : g (n+q)=g n := by
    have l := tab n
    have h := tab (n+q)
    have m : (n+q)%13=n%13 := by omega
    rw [m] at h
    simp [P4,x,y] at l h
    have t : ∀ i : Fin 13, get block4 i.val < 4 := by decide +kernel
    have t' : get block4 (n%13) < 4 := t ⟨_,by omega⟩
    omega
  rcases side with e|e
  · let R := fun n : Nat => if n%13=5 then 1 else if n%13=12 then 2 else 0
    apply reflect_order sg pos tail bound hq R
    · intro n
      unfold R
      rw [show (n+q)%13=n%13 by omega]
    · intro n _ h
      unfold R at h
      exact fixed n (by split at h <;> omega) (by split at h <;> first | omega | (split at h <;> omega))
    intro n s sm nz
    by_cases t : s%13=6
    · exact .inr (e s sm t)
    have := safe s sm
    simp only [List.mem_cons,List.not_mem_nil] at this
    left
    unfold R at *
    repeat' first | split at nz | split
    all_goals omega
  · let R := fun n : Nat => if n%13=5 then 2 else if n%13=12 then 1 else 0
    apply reflect_order sg pos tail bound hq R
    · intro n
      unfold R
      rw [show (n+q)%13=n%13 by omega]
    · intro n _ h
      unfold R at h
      exact fixed n (by split at h <;> omega) (by split at h <;> first | omega | (split at h <;> omega))
    intro n s sm nz
    by_cases t : s%13=7
    · exact .inr (e s sm t)
    have := safe s sm
    simp only [List.mem_cons,List.not_mem_nil] at this
    left
    unfold R at *
    repeat' first | split at nz | split
    all_goals omega

/-- More general than opposite individual steps: one side can contain
    arbitrary many moves, the other need only cover their reflections. -/
theorem paired7 {S g p a q M A} (hs : Positive S) (sg : IsSG S g)
    (pos : 0<p) (tail : From g p a) (bound : ∀ s, S s → s≤M)
    (choice : A ∈ choices7) (pref : Prefix S A) (safe : Avoids S [0,1,6,7,12])
    (hq : 0<q) (mod : q%13=0)
    (side : (Covered S q 9 ∧ Covered S q 11) ∨ (Covered S q 2 ∧ Covered S q 4)) :
    From g q a := by
  have b := base7 choice pref safe
  have hw := word_of_prefix hs sg pref (verify7 A choice)
  have tab := palette (by decide) hs sg hw b.1 b.2 (test7 A choice)
  let live := fun r : Nat => r=6 ∨ r=8 ∨ r=10 ∨ r=12
  have fixed (n) (x : ¬live (n%13)) : g (n+q)=g n := by
    have l := tab n
    have h := tab (n+q)
    have m : (n+q)%13=n%13 := by omega
    rw [m] at h
    unfold live at x
    simp [P7,x] at l h
    have t : ∀ i : Fin 13, ¬(i.val=6 ∨ i.val=8 ∨ i.val=10 ∨ i.val=12) →
        get block7 i.val < 4 := by decide +kernel
    have t' : get block7 (n%13) < 4 := t ⟨_,by omega⟩ x
    omega
  rcases side with e|e
  · let R := fun n : Nat => if n%13=6 ∨ n%13=8 ∨ n%13=10 ∨ n%13=12 then n%13 else 0
    apply reflect_order sg pos tail bound hq R
    · intro n; unfold R; rw [show (n+q)%13=n%13 by omega]
    · intro n _ h
      apply fixed
      unfold live
      unfold R at h
      split at h <;> omega
    intro n s sm nz
    by_cases t : s%13=9
    · exact .inr (e.1 s sm t)
    by_cases u : s%13=11
    · exact .inr (e.2 s sm u)
    have := safe s sm
    simp only [List.mem_cons,List.not_mem_nil] at this
    left
    unfold R at *
    repeat' first | split at nz | split
    all_goals omega
  · let R := fun n : Nat => if n%13=6 ∨ n%13=8 ∨ n%13=10 ∨ n%13=12 then 13-n%13 else 0
    apply reflect_order sg pos tail bound hq R
    · intro n; unfold R; rw [show (n+q)%13=n%13 by omega]
    · intro n _ h
      apply fixed
      unfold live
      unfold R at h
      split at h <;> omega
    intro n s sm nz
    by_cases t : s%13=2
    · exact .inr (e.1 s sm t)
    by_cases u : s%13=4
    · exact .inr (e.2 s sm u)
    have := safe s sm
    simp only [List.mem_cons,List.not_mem_nil] at this
    left
    unfold R at *
    repeat' first | split at nz | split
    all_goals omega

end Height13

