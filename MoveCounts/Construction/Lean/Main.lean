import ExactCost
import Columns

namespace T1
open Height13
set_option exponentiation.threshold 50000

/-- Original quantifiers plus explicit witnesses for the smallest table here,
    and exact full-word representation costs for the two n=2 games. -/
theorem main :
    Feasible PureExp.profile 39 7 12194 ∧
    Feasible PureExp.profile 42 6 19162 ∧
    Feasible Four.profile 73 6 13936 ∧
    Feasible Four.profile 77 5 36582 ∧
    (∀ n, 2≤n → Member PureExp.profile (Twin.ToFew.steps n) (Twin.ToFew.game n)
      39 7 90 (12194*n-3417) (12194*n*2^n) 12194) ∧
    (∀ k M, FewCost.FullDst (Counter.loss (Counter.moves 2)) k M ↔ 43≤k ∧ 23974≤M) ∧
    (∀ k M, FewCost.FullDst (Counter.loss (Twin.moves 2)) k M ↔ 39≤k ∧ 20971≤M) :=
  ⟨Twin.ToFew.feasible,Twin.ToSolo.feasible,Twin.ToFour.feasible,Twin.ToSharp.feasible,
   Twin.ToFew.family,fun k M => (FewCost.old_exact (N:=191046) (by decide) k M).2,
   fun k M => (FewCost.new_exact (N:=103686) (by decide) k M).2⟩

end T1
