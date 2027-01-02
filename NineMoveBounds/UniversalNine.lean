import NineSides
namespace PhaseCount
open PureGame PureGame.Rigidity

theorem exponentCut {X : List Nat} {g : Nat → Nat} {p M c : Nat}
    (sg : IsSG (fun s => s ∈ X) g) (pos : ∀ s ∈ X, 0<s ∧ s≤M)
    (len : X.length ≤ 9) (hp : Pure (fun n => g n=0) 13) (l : Least g p)
    (large : 6852≤M) (hc : 0<c) (exp : 2^M ≤ p^c) :
    2≤c ∧ (c≤4 → Losses g 7) ∧
    (Losses g 4 → 5≤c ∧ (c=5 → fewLags (fun s => s ∈ X) false ∧
      ¬fewLags (fun s => s ∈ X) true)) := by
  by_cases small : c≤5
  · rcases smallExponent sg pos len hp l large exp small with seven|⟨_,eq,h,k⟩
    · refine ⟨sevenExponent sg pos len seven l hc (by omega) exp,fun _ => seven,?_⟩
      intro four
      exact False.elim ((by decide : ¬(4%13=0 ∨ 4%13=1 ∨ 4%13=7))
        ((seven 4).mp ((four 4).mpr (by decide))))
    exact ⟨by omega,fun _ => False.elim (by omega),fun _ => ⟨by omega,fun _ => ⟨h,k⟩⟩⟩
  exact ⟨by omega,fun _ => False.elim (by omega),fun _ => ⟨by omega,fun _ => False.elim (by omega)⟩⟩

end PhaseCount
