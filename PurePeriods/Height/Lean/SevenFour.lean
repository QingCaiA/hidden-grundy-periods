import Exclusions
import Four
import Six

namespace Height13
open PureGame PureGame.Rigidity Delay

theorem setup4 {S g} (hs : Positive S) (sg : IsSG S g)
    (word : (fun n => g n=0)=Four.profile) (long : ¬ Pure g 13) :
    Prefix S choice4 ∧ Avoids S [0,1,3,4,9,10,12] := by
  have w : Pure (fun n => g n=0) 13 := word.symm ▸ Four.pure_profile
  have pref : Prefix S choice4 := by
    rcases (boundary13_iff hs sg w).mp long with ⟨h,_⟩|⟨_,_,h⟩
    · have l : g 4=0 := (congrFun word 4).mpr (by decide)
      exact False.elim ((show ¬ (4%13=0 ∨ 4%13=1 ∨ 4%13=7) by decide) ((h 4).mp l))
    exact h
  rcases (classify13 hs sg).mp ⟨w,long⟩ with ⟨⟨A,h,t⟩,_⟩|h
  · have three := (t 3 (by decide)).mpr ((show ∀ x ∈ choices7, 3 ∈ x by decide +kernel) A h)
    exact False.elim ((show 3 ∉ choice4 by decide) ((pref 3 (by decide)).mp three))
  exact h

/-- If the period exceeds the sum with step 6, each direction must
    have two distinct delays. Even the SG height is unrestricted. -/
theorem many4 {S g M p} (hs : Positive S) (sg : IsSG S g)
    (word : (fun n => g n=0)=Four.profile)
    (bound : ∀ s, S s → s≤M) (least : Least g p) (long : 13<p) (big : M+6<p) :
    (∀ s ∈ F4, S s) ∧
    ∃ u v w, S u ∧ u%13=6 ∧ u≠6 ∧ S v ∧ v%13=7 ∧ S w ∧ w%13=7 ∧ w≠v := by
  have np : ¬ Pure g 13 := fun e => Nat.not_lt_of_le (least.2 _ (asTail e)) long
  obtain ⟨pr,safe⟩ := setup4 hs sg word np
  have base := base4 pr safe
  have ex : ∃ s, S s ∧ s%13=7 := by
    apply Classical.byContradiction
    intro no
    have h := unchanged4 hs sg base (fun s ss e => no ⟨s,ss,e⟩)
    have t : Tail g 13 := h.symm ▸ fiveTail
    exact Nat.not_lt_of_le (least.2 _ t) long
  obtain ⟨v,sv,mv⟩ := ex
  have six : S 6 := base.1 6 (by decide)
  have fail (e : Covered S (v+6) 6 ∨ Covered S (v+6) 7) : False := by
    obtain ⟨pos,N,h⟩ := least.1
    have t := paired4 hs sg pos (a:=N) h bound pr safe (by omega : 0<v+6) (by omega) e
    have := least.2 (v+6) ⟨by omega,N,t⟩
    have := bound v sv
    omega
  have a : ∃ u, S u ∧ u%13=6 ∧ u≠6 := by
    apply Classical.byContradiction
    intro no
    exact fail (.inl fun u su mu => ⟨v,sv,.inl (by
      have : ¬ u≠6 := fun e => no ⟨u,su,mu,e⟩
      omega)⟩)
  have b : ∃ w, S w ∧ w%13=7 ∧ w≠v := by
    apply Classical.byContradiction
    intro no
    exact fail (.inr fun w sw mw => ⟨6,six,.inl (by
      have : ¬ w≠v := fun e => no ⟨w,sw,mw,e⟩
      omega)⟩)
  obtain ⟨u,su,mu,ne⟩ := a
  obtain ⟨w,sw,mw,nw⟩ := b
  exact ⟨base.1,u,v,w,su,mu,ne,sv,mv,sw,mw,nw⟩

theorem seven4 {L : List Nat} {g M p} (hs : Positive (Delay.mem L))
    (sg : IsSG (Delay.mem L) g) (word : (fun n => g n=0)=Four.profile)
    (bound : ∀ s, Delay.mem L s → s≤M) (least : Least g p) (small : L.length≤7) :
    p≤13 ∨ p≤M+6 := by
  by_cases b : p≤13 ∨ p≤M+6
  · exact b
  obtain ⟨base,u,v,w,su,mu,ne,sv,mv,sw,mw,nw⟩ :=
    many4 hs sg word bound least (by omega) (by omega)
  have nd : (u::v::w::F4).Nodup := by
    simp only [List.nodup_cons,List.mem_cons]
    have nu : u ∉ F4 := by simp [F4];omega
    have nv : v ∉ F4 := by simp [F4];omega
    have nx : w ∉ F4 := by simp [F4];omega
    exact ⟨fun h => h.elim (by omega) (fun i => i.elim (by omega) nu),
      fun h => h.elim (by omega) nv,nx,by decide⟩
  have sub : u::v::w::F4 ⊆ L := by
    intro i h
    simp only [List.mem_cons] at h
    rcases h with rfl|rfl|rfl|h
    · exact su
    · exact sv
    · exact sw
    exact base i h
  have le : 8 ≤ L.length := nd.length_le_of_subset sub
  omega

end Height13

