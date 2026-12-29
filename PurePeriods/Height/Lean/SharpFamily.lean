import Instances
import Sharp

namespace Height13
open R16 PureExp
set_option maxRecDepth 50000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 55000

namespace Sharp

def common : List Nat := image 273 offsets Counter.base ++ fixed
def game (n : Nat) := code (source n)

theorem base :
    common.Nodup ∧ common.length=83 ∧ 52020 ∈ common ∧
    ∀ s ∈ common, 0<s ∧ s≤52020 := by decide +kernel

theorem equality (n : Nat) :
    mem ((52416*n-32949) :: (52416*n-32883) :: common) =
      lift (mem (Counter.moves n)) := by
  unfold lift
  rw [← rule_eq]
  have a : 273*Counter.extra n-189=52416*n-32949 := by
    unfold Counter.extra Counter.q Counter.offset
    omega
  have b : 273*Counter.extra n-123=52416*n-32883 := by
    unfold Counter.extra Counter.q Counter.offset
    omega
  simp only [Counter.moves,image,List.flatMap_cons,offsets,List.map_cons,List.map_nil,
    List.cons_append,List.nil_append,common,a,b]

theorem family (n : Nat) (hn : 2≤n) :
    Member Four.profile ((52416*n-32949) :: (52416*n-32883) :: common)
      (game n) 85 5 57 (52416*n-32883) (52416*n*2^n) 52416 := by
  obtain ⟨nd,len,_,bd⟩ := base
  have order : 52020 < 52416*n-32949 ∧ 52416*n-32949 < 52416*n-32883 := by omega
  obtain ⟨_,sg,un,z,cap,att,_,per⟩ :=
    general (T:=mem (Counter.moves n)) (Counter.positive hn) (contains_one n) (source_out hn)
  have spec := exact_transfer (u:=65) hn (by decide : 0<273) per
  rw [show 273*(192*n*2^n)=52416*n*2^n by rw [← Nat.mul_assoc,← Nat.mul_assoc]] at spec
  rw [← equality] at sg un
  refine ⟨?_,by rw [List.length_cons,List.length_cons,len], List.mem_cons_of_mem _ List.mem_cons_self,
    ?_,sg,un,z,cap,att,spec.1,spec.2.1,spec.2.2,growth (by decide) hn (by omega)⟩
  · rw [List.nodup_cons,List.nodup_cons,List.mem_cons]
    refine ⟨?_,?_,nd⟩
    · rintro (e|e)
      · omega
      have := bd _ e
      omega
    intro e
    have := bd _ e
    omega
  intro s h
  rw [List.mem_cons,List.mem_cons] at h
  rcases h with e|e|e
  · omega
  · omega
  have := bd _ e
  omega

end Sharp

end Height13
