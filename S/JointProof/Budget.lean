import Reverse

namespace Hidden
open PureGame

variable {T P : Nat → Prop} {S : List Nat} {g : Nat → Nat} {L : Nat}

theorem unpack_spec (ht : Starts T 1) (h2 : T 2) (hp : IsLoss T P)
    (hg : IsSG (memOf S) g) (eq : Matches T P g L) (hL : 0 < L) :
    Positive (memOf (unpack S)) ∧ (unpack S).length + 5 ≤ S.length ∧
    (∀ i, i < L → (lost (unpack S) i ↔ P i)) ∧
    (∀ t ∈ unpack S, ∃ s ∈ S, 13*t-4 ≤ s) := by
  have pos : Positive (memOf (unpack S)) := fun _ h => (channels.mp h).1
  refine ⟨pos,(overhead hg (fun _ => initial_pair ht h2 hp eq hL)).2,?_,?_⟩
  · intro i
    induction i using Nat.strongRecOn with
    | ind i ih =>
      intro hi
      rw [plays pos i]
      constructor
      · intro h
        apply Classical.byContradiction
        intro neg
        obtain ⟨t,hs,le,w⟩ := cover ht h2 hp hg eq hi neg
        have := pos t hs
        exact h ⟨t,hs,le,(ih _ (by omega) (by omega)).mpr w⟩
      · rintro pi ⟨t,hs,le,w⟩
        have := pos t hs
        exact safe ht h2 hp hg eq hi pi ⟨t,hs,le,(ih _ (by omega) (by omega)).mp w⟩
  · intro t h
    rcases (channels.mp h).2 with a|a
    · exact ⟨_,a,Nat.le_refl _⟩
    · exact ⟨_,a,by omega⟩

theorem thin (S : List Nat) :
    ∃ U : List Nat, U.Nodup ∧ U.length ≤ S.length ∧ memOf U = memOf S := by
  induction S with
  | nil => exact ⟨[],by decide,Nat.le_refl _,rfl⟩
  | cons a S ih =>
    obtain ⟨U,nd,le,e⟩ := ih
    have sub (s : Nat) : s ∈ U ↔ s ∈ S := Iff.of_eq (congrFun e s)
    by_cases h : a ∈ U
    · refine ⟨U,nd,by rw [List.length_cons]; omega,?_⟩
      funext s
      apply propext
      simp only [memOf,List.mem_cons,← sub]
      grind
    · refine ⟨a::U,List.nodup_cons.mpr ⟨h,nd⟩,by simp only [List.length_cons]; omega,?_⟩
      funext s
      simp only [memOf,List.mem_cons,sub]

/-- Source outcome budget and coded mex budget both allow arbitrary
    positive lists of distinct steps. -/
def SourceFits (P : Nat → Prop) (L k M : Nat) : Prop :=
  ∃ U : List Nat, U.Nodup ∧ Positive (memOf U) ∧ U.length ≤ k ∧
    (∀ s ∈ U, s ≤ M) ∧ ∀ i, i < L → (lost U i ↔ P i)

def TargetFits (T P : Nat → Prop) (L k M : Nat) : Prop :=
  ∃ S : List Nat, S.Nodup ∧ Positive (memOf S) ∧ S.length ≤ k ∧
    (∀ s ∈ S, s ≤ M) ∧ ∃ g, IsSG (memOf S) g ∧ Matches T P g L

theorem forces_two (ht : Starts T 1) (h2 : T 2) (hp : IsLoss T P)
    (hs : Positive (memOf S)) (hL : 3 ≤ L)
    (eq : ∀ i, i < L → (lost S i ↔ P i)) :
    Starts (memOf S) 1 ∧ memOf S 2 := by
  have p0 : P 0 := first_loss ht hp (by decide)
  have p1 : ¬ P 1 := fun h => (hp 1).mp h ⟨1,ht.2.1,by decide,p0⟩
  have p2 : ¬ P 2 := fun h => (hp 2).mp h ⟨2,h2,by decide,p0⟩
  have force (i : Nat) (hi : i ≤ 2) (h : ¬ P i) : memOf S i := by
    have hit : Hit (memOf S) (lost S) i := by
      apply Classical.byContradiction
      exact fun no => h ((eq i (by omega)).mp ((plays hs i).mpr no))
    obtain ⟨s,a,le,e⟩ := hit
    have b := hs s a
    have ne : i-s ≠ 1 := by
      intro bad
      rw [bad] at e
      exact p1 ((eq _ (by omega)).mp e)
    rwa [show i=s by omega]
  exact ⟨⟨hs,force 1 (by decide) p1,hs⟩, force 2 (by decide) p2⟩

theorem recode (ht : Starts T 1) (h2 : T 2) (hp : IsLoss T P)
    (hs : Positive (memOf S)) (hL : 3 ≤ L)
    (eq : ∀ i, i < L → (lost S i ↔ P i)) :
    IsSG (memOf (liftList S)) (encodeList S) ∧ Matches T P (encodeList S) L := by
  obtain ⟨min,twoS⟩ := forces_two ht h2 hp hs hL eq
  refine ⟨lift_sg min,?_⟩
  intro n hn
  unfold encodeList game
  by_cases h : 1 ≤ n/13
  · rw [after min twoS (plays hs) h,after ht h2 hp h]
    unfold digit
    rw [propext (eq (n/13-1) (by omega))]
  · rw [before min (by omega),before ht (by omega)]

/-- The cost transformation is sharp simultaneously in cardinality and
    largest allowed step, including limits not aligned on the 13-grid. -/
theorem budget (ht : Starts T 1) (h2 : T 2) (hp : IsLoss T P)
    (hL : 3 ≤ L) (k M : Nat) :
    TargetFits T P L (k+5) M ↔ SourceFits P L k ((M+4)/13) := by
  constructor
  · rintro ⟨S,_,_,len,bnd,g,hg,eq⟩
    obtain ⟨pos,le,agree,b⟩ := unpack_spec ht h2 hp hg eq (by omega)
    obtain ⟨U,nd,lu,same⟩ := thin (unpack S)
    have up : Positive (memOf U) := by rw [same]; exact pos
    refine ⟨U,nd,up,by omega,?_,?_⟩
    · intro t h
      have mem : memOf (unpack S) t := by rw [← same]; exact h
      obtain ⟨s,hs,lo⟩ := b t mem
      have := bnd s hs
      omega
    · intro i hi
      unfold lost
      rw [bridge up,same,← bridge pos]
      exact agree i hi
  · rintro ⟨U,_,pos,len,bnd,eq⟩
    obtain ⟨_,twoU⟩ := forces_two ht h2 hp pos hL eq
    have max := bnd 2 twoU
    obtain ⟨hg,h⟩ := recode ht h2 hp pos hL eq
    obtain ⟨S,nd,le,same⟩ := thin (liftList U)
    have size : (liftList U).length = U.length+5 := by simp [liftList,short]
    refine ⟨S,nd,?_,by omega,?_,encodeList U,?_,h⟩
    · rw [same,mem_lift]
      exact lift_positive pos
    · intro s hs
      change memOf S s at hs
      rw [same,mem_lift] at hs
      rcases hs with e|e|e|e|e|⟨t,ht',rfl⟩
      all_goals first | omega | have := bnd t ht'; omega
    · rw [same]
      exact hg

theorem inverse39 {S : List Nat} {g : Nat → Nat}
    (hg : IsSG (memOf S) g) (eq : ∀ i, i < 27313 → g i = values 2 i) : 39 ≤ S.length := by
  have ht := starts (n:=2) (by decide)
  have h : Matches (Counter.source 2) (Counter.losses 2) g 2100 := eq
  obtain ⟨pos,le,agree,_⟩ := unpack_spec ht (two 2) (plays ht.1) hg h (by decide)
  have lo : 34 ≤ (unpack S).length := by
    apply Counter.Inverse.lower (Counter.plays pos)
    intro i hi
    exact Bool.eq_iff_iff.mpr (agree i hi)
  omega

end Hidden
