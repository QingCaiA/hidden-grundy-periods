import Transfer
noncomputable section

namespace Twin
open Height13
open PureExp (mem)
set_option maxRecDepth 100000
set_option maxHeartbeats 36000000
set_option exponentiation.threshold 50000

namespace ToFew
open Height13.Few

def common : List Nat := image 91 offsets Twin.base ++ fixed
def steps (n : Nat) := (12194*n-5783) :: (12194*n-3417) :: common
def game (n : Nat) := code (source n)

theorem constants :
    common.Nodup ∧ common.length=37 ∧ 11689 ∈ common ∧
    ∀ s ∈ common, 0<s ∧ s≤11689 := by decide +kernel

theorem equality (n : Nat) : mem (steps n) = lift (mem (moves n)) := by
  unfold lift
  rw [← rule_eq]
  have a0 : 91*extra 63 n-50=12194*n-5783 := by unfold extra Twin.q; omega
  have a1 : 91*extra 37 n-50=12194*n-3417 := by unfold extra Twin.q; omega
  simp only [moves,image,List.flatMap_cons,offsets,List.map_cons,List.map_nil,
    List.cons_append,List.nil_append,steps,common,a0,a1]

theorem family (n : Nat) (hn : 2≤n) :
    Member PureExp.profile (steps n) (game n) 39 7 90 (12194*n-3417) (12194*n*2^n) 12194 := by
  obtain ⟨nd,len,_,bd⟩ := constants
  have big : 11689 < (12194*n-5783) ∧ (12194*n-5783) < (12194*n-3417) := by omega
  refine Twin.certify (e:=90) (u:=0) hn certificate zero (by decide) (by decide +kernel)
    rfl (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_ (by omega) (equality n)
  · simp only [steps,List.nodup_cons,List.mem_cons]
    refine ⟨?_,?_,nd⟩
    · rintro (e|e)
      · omega
      have := bd _ e
      omega
    · intro e
      have := bd _ e
      omega
  · simp only [steps,List.length_cons,len]
  · simp [steps]
  · intro s h
    simp only [steps,List.mem_cons] at h
    rcases h with e|e|e
    · omega
    · omega
    have := bd _ e
    omega

theorem feasible : Feasible PureExp.profile 39 7 12194 := by
  apply realize (by decide) PureExp.pure_profile PureExp.profile_least
  intro N
  exact ⟨_,_,_,_,_,by omega,family (N+2) (by omega)⟩

end ToFew

namespace ToSolo
open Height13.Solo

def common : List Nat := image 143 offsets Twin.base ++ fixed
def steps (n : Nat) := (19162*n-9109) :: (19162*n-5391) :: common
def game (n : Nat) := code (source n)

theorem constants :
    common.Nodup ∧ common.length=40 ∧ 18347 ∈ common ∧
    ∀ s ∈ common, 0<s ∧ s≤18347 := by decide +kernel

theorem equality (n : Nat) : mem (steps n) = lift (mem (moves n)) := by
  unfold lift
  rw [← rule_eq]
  have a0 : 143*extra 63 n-100=19162*n-9109 := by unfold extra Twin.q; omega
  have a1 : 143*extra 37 n-100=19162*n-5391 := by unfold extra Twin.q; omega
  simp only [moves,image,List.flatMap_cons,offsets,List.map_cons,List.map_nil,
    List.cons_append,List.nil_append,steps,common,a0,a1]

theorem family (n : Nat) (hn : 2≤n) :
    Member PureExp.profile (steps n) (game n) 42 6 47 (19162*n-5391) (19162*n*2^n) 19162 := by
  obtain ⟨nd,len,_,bd⟩ := constants
  have big : 18347 < (19162*n-9109) ∧ (19162*n-9109) < (19162*n-5391) := by omega
  refine Twin.certify (e:=138) (u:=4) hn certificate zero (by decide) (by decide +kernel)
    rfl (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_ (by omega) (equality n)
  · simp only [steps,List.nodup_cons,List.mem_cons]
    refine ⟨?_,?_,nd⟩
    · rintro (e|e)
      · omega
      have := bd _ e
      omega
    · intro e
      have := bd _ e
      omega
  · simp only [steps,List.length_cons,len]
  · simp [steps]
  · intro s h
    simp only [steps,List.mem_cons] at h
    rcases h with e|e|e
    · omega
    · omega
    have := bd _ e
    omega

theorem feasible : Feasible PureExp.profile 42 6 19162 := by
  apply realize (by decide) PureExp.pure_profile PureExp.profile_least
  intro N
  exact ⟨_,_,_,_,_,by omega,family (N+2) (by omega)⟩

end ToSolo

namespace ToFour
open Height13.Four

def common : List Nat := image 104 offsets Twin.base ++ fixed
def steps (n : Nat) := (13936*n-6611) :: (13936*n-6571) :: (13936*n-3907) :: (13936*n-3867) :: common
def game (n : Nat) := code (source n)

theorem constants :
    common.Nodup ∧ common.length=69 ∧ 13397 ∈ common ∧
    ∀ s ∈ common, 0<s ∧ s≤13397 := by decide +kernel

theorem equality (n : Nat) : mem (steps n) = lift (mem (moves n)) := by
  unfold lift
  rw [← rule_eq]
  have a0 : 104*extra 63 n-59=13936*n-6611 := by unfold extra Twin.q; omega
  have a1 : 104*extra 63 n-19=13936*n-6571 := by unfold extra Twin.q; omega
  have a2 : 104*extra 37 n-59=13936*n-3907 := by unfold extra Twin.q; omega
  have a3 : 104*extra 37 n-19=13936*n-3867 := by unfold extra Twin.q; omega
  simp only [moves,image,List.flatMap_cons,offsets,List.map_cons,List.map_nil,
    List.cons_append,List.nil_append,steps,common,a0,a1,a2,a3]

theorem family (n : Nat) (hn : 2≤n) :
    Member Four.profile (steps n) (game n) 73 6 90 (13936*n-3867) (13936*n*2^n) 13936 := by
  obtain ⟨nd,len,_,bd⟩ := constants
  have big : 13397 < (13936*n-6611) ∧ (13936*n-6611) < (13936*n-6571) ∧ (13936*n-6571) < (13936*n-3907) ∧ (13936*n-3907) < (13936*n-3867) := by omega
  refine Twin.certify (e:=77) (u:=26) hn certificate zero (by decide) (by decide +kernel)
    rfl (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_ (by omega) (equality n)
  · simp only [steps,List.nodup_cons,List.mem_cons]
    refine ⟨?_,?_,?_,?_,nd⟩
    · rintro (e|e|e|e)
      · omega
      · omega
      · omega
      have := bd _ e
      omega
    · rintro (e|e|e)
      · omega
      · omega
      have := bd _ e
      omega
    · rintro (e|e)
      · omega
      have := bd _ e
      omega
    · intro e
      have := bd _ e
      omega
  · simp only [steps,List.length_cons,len]
  · simp [steps]
  · intro s h
    simp only [steps,List.mem_cons] at h
    rcases h with e|e|e|e|e
    · omega
    · omega
    · omega
    · omega
    have := bd _ e
    omega

theorem feasible : Feasible Four.profile 73 6 13936 := by
  apply realize (by decide) Four.pure_profile Four.profile_least
  intro N
  exact ⟨_,_,_,_,_,by omega,family (N+2) (by omega)⟩

end ToFour

namespace ToSharp
open Height13.Sharp

def common : List Nat := image 273 offsets Twin.base ++ fixed
def steps (n : Nat) := (36582*n-17388) :: (36582*n-17322) :: (36582*n-10290) :: (36582*n-10224) :: common
def game (n : Nat) := code (source n)

theorem constants :
    common.Nodup ∧ common.length=73 ∧ 35094 ∈ common ∧
    ∀ s ∈ common, 0<s ∧ s≤35094 := by decide +kernel

theorem equality (n : Nat) : mem (steps n) = lift (mem (moves n)) := by
  unfold lift
  rw [← rule_eq]
  have a0 : 273*extra 63 n-189=36582*n-17388 := by unfold extra Twin.q; omega
  have a1 : 273*extra 63 n-123=36582*n-17322 := by unfold extra Twin.q; omega
  have a2 : 273*extra 37 n-189=36582*n-10290 := by unfold extra Twin.q; omega
  have a3 : 273*extra 37 n-123=36582*n-10224 := by unfold extra Twin.q; omega
  simp only [moves,image,List.flatMap_cons,offsets,List.map_cons,List.map_nil,
    List.cons_append,List.nil_append,steps,common,a0,a1,a2,a3]

theorem family (n : Nat) (hn : 2≤n) :
    Member Four.profile (steps n) (game n) 77 5 57 (36582*n-10224) (36582*n*2^n) 36582 := by
  obtain ⟨nd,len,_,bd⟩ := constants
  have big : 35094 < (36582*n-17388) ∧ (36582*n-17388) < (36582*n-17322) ∧ (36582*n-17322) < (36582*n-10290) ∧ (36582*n-10290) < (36582*n-10224) := by omega
  refine Twin.certify (e:=207) (u:=65) hn certificate zero (by decide) (by decide +kernel)
    rfl (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_ (by omega) (equality n)
  · simp only [steps,List.nodup_cons,List.mem_cons]
    refine ⟨?_,?_,?_,?_,nd⟩
    · rintro (e|e|e|e)
      · omega
      · omega
      · omega
      have := bd _ e
      omega
    · rintro (e|e|e)
      · omega
      · omega
      have := bd _ e
      omega
    · rintro (e|e)
      · omega
      have := bd _ e
      omega
    · intro e
      have := bd _ e
      omega
  · simp only [steps,List.length_cons,len]
  · simp [steps]
  · intro s h
    simp only [steps,List.mem_cons] at h
    rcases h with e|e|e|e|e
    · omega
    · omega
    · omega
    · omega
    have := bd _ e
    omega

theorem feasible : Feasible Four.profile 77 5 36582 := by
  apply realize (by decide) Four.pure_profile Four.profile_least
  intro N
  exact ⟨_,_,_,_,_,by omega,family (N+2) (by omega)⟩

end ToSharp

end Twin
