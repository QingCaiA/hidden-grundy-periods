import Low
import Few
import Four
import Solo
import Family

namespace Height13
open R16 PureExp
set_option maxRecDepth 50000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 30000

def image (B : Nat) (ds : List Nat) (T : List Nat) :=
  T.flatMap fun t => ds.map fun d => B*t-d

theorem rule_eq (B : Nat) (ds F T : List Nat) :
    mem (image B ds T ++ F) = Ports.moves B F ds (mem T) := by
  funext s
  apply propext
  simp only [mem,image,List.mem_append,List.mem_flatMap,List.mem_map,Ports.moves]
  rw [or_comm]
  simp only [eq_comm]

theorem contains_one (n : Nat) : mem (Counter.moves n) 1 := by
  exact List.mem_cons_of_mem _ List.mem_cons_self

theorem exact_transfer {B u n : Nat} {g : Nat → Nat} (hn : 2≤n) (hb : 0<B)
    (e : ∀ d N, Rep g d N ↔ ∃ q, d=B*q ∧ Rep (source n) q ((N+u)/B)) :
    let p := B*(192*n*2^n)
    PureGame.Pure g p ∧ PureGame.Least g p ∧
    ∀ d N, Rep g d N ↔ 0<d ∧ p ∣ d := by
  obtain ⟨pos,pure,least⟩ := source_period hn
  let p := B*(192*n*2^n)
  have t : Rep g p 0 := (e p 0).mpr ⟨_,rfl,pos,fun i _ => pure i⟩
  have a : PureGame.Pure g p := ⟨Nat.mul_pos hb pos,fun i => t.2 _ (Nat.zero_le i)⟩
  have b (d) (h : PureGame.Tail g d) : p ∣ d := by
    obtain ⟨hd,N,h⟩ := h
    obtain ⟨q,rfl,_,x⟩ := (e d N).mp ⟨hd,h⟩
    obtain ⟨k,w⟩ := least q ⟨_,x⟩
    exact ⟨k,by rw [w]; unfold p; rw [Nat.mul_assoc B]⟩
  refine ⟨a,⟨⟨t.1,0,t.2⟩, fun d hd => Nat.le_of_dvd hd.1 (b d hd)⟩,?_⟩
  intro d N
  constructor
  · exact fun h => ⟨h.1,b d ⟨h.1,N,h.2⟩⟩
  rintro ⟨hd,⟨k,rfl⟩⟩
  refine ⟨hd,fun i _ => ?_⟩
  change g (i+p*k)=g i
  clear hd
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ,← Nat.add_assoc,a.2,ih]

theorem growth {M c n : Nat} (hc : 0<c) (hn : 2≤n) (b : M≤c*n) :
    2^M ≤ (c*n*2^n)^c := by
  have a : 2^n ≤ c*n*2^n := Nat.le_mul_of_pos_left _ (Nat.mul_pos hc (by omega))
  calc
    2^M ≤ 2^(n*c) := Nat.pow_le_pow_right (by decide) (by rwa [Nat.mul_comm])
    _ = (2^n)^c := Nat.pow_mul _ _ _
    _ ≤ (c*n*2^n)^c := Nat.pow_le_pow_left a c

/-- Concrete witness with height attained, measured at the actual maximum.
    Period minimality compares every positive tail shift, including late ones. -/
def Member (W : Nat → Prop) (S : List Nat) (g : Nat → Nat) (k H i M p c : Nat) : Prop :=
  S.Nodup ∧ S.length=k ∧ M ∈ S ∧ (∀ s ∈ S, 0<s ∧ s≤M) ∧
  PureGame.IsSG (mem S) g ∧ (∀ f, PureGame.IsSG (mem S) f → f=g) ∧
  (fun j => g j=0)=W ∧ (∀ j, g j≤H) ∧ g i=H ∧
  PureGame.Pure g p ∧ PureGame.Least g p ∧
  (∀ d N, Rep g d N ↔ 0<d ∧ p ∣ d) ∧ 2^M ≤ p^c

namespace Low

def common : List Nat := image 117 offsets Counter.base ++ fixed
def game (n : Nat) := code (source n)

theorem base :
    common.Nodup ∧ common.length=75 ∧ 22338 ∈ common ∧
    ∀ s ∈ common, 0<s ∧ s≤22338 := by decide +kernel

theorem equality (n : Nat) :
    mem ((22464*n-14068) :: (22464*n-14049) :: common) =
      lift (mem (Counter.moves n)) := by
  unfold lift
  rw [← rule_eq]
  have a : 117*Counter.extra n-28=22464*n-14068 := by
    unfold Counter.extra Counter.q Counter.offset
    omega
  have b : 117*Counter.extra n-9=22464*n-14049 := by
    unfold Counter.extra Counter.q Counter.offset
    omega
  simp only [Counter.moves,image,List.flatMap_cons,offsets,List.map_cons,List.map_nil,
    List.cons_append,List.nil_append,common,a,b]

theorem family (n : Nat) (hn : 2≤n) :
    Member PureExp.profile ((22464*n-14068) :: (22464*n-14049) :: common)
      (game n) 77 6 153 (22464*n-14049) (22464*n*2^n) 22464 := by
  obtain ⟨nd,len,_,bd⟩ := base
  have order : 22338 < 22464*n-14068 ∧ 22464*n-14068 < 22464*n-14049 := by omega
  obtain ⟨_,sg,un,z,cap,att,_,per⟩ :=
    general (T:=mem (Counter.moves n)) (Counter.positive hn) (contains_one n) (source_out hn)
  have spec := exact_transfer (u:=28) hn (by decide : 0<117) per
  rw [show 117*(192*n*2^n)=22464*n*2^n by rw [← Nat.mul_assoc,← Nat.mul_assoc]] at spec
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

end Low

namespace Few

def common : List Nat := image 91 offsets Counter.base ++ fixed
def game (n : Nat) := code (source n)

theorem base :
    common.Nodup ∧ common.length=42 ∧ 17331 ∈ common ∧
    ∀ s ∈ common, 0<s ∧ s≤17331 := by decide +kernel

theorem equality (n : Nat) :
    mem ((17472*n-10970) :: common) = lift (mem (Counter.moves n)) := by
  unfold lift
  rw [← rule_eq]
  have a : 91*Counter.extra n-50=17472*n-10970 := by
    unfold Counter.extra Counter.q Counter.offset
    omega
  simp only [Counter.moves,image,List.flatMap_cons,offsets,List.map_cons,List.map_nil,
    List.cons_append,List.nil_append,common,a]

theorem family (n : Nat) (hn : 2≤n) :
    Member PureExp.profile ((17472*n-10970) :: common)
      (game n) 43 7 90 (17472*n-10970) (17472*n*2^n) 17472 := by
  obtain ⟨nd,len,_,bd⟩ := base
  have big : 17331 < 17472*n-10970 := by omega
  obtain ⟨_,sg,un,z,cap,att,_,per⟩ :=
    general (T:=mem (Counter.moves n)) (Counter.positive hn) (contains_one n) (source_out hn)
  have spec := exact_transfer (u:=0) hn (by decide : 0<91) per
  rw [show 91*(192*n*2^n)=17472*n*2^n by rw [← Nat.mul_assoc,← Nat.mul_assoc]] at spec
  rw [← equality] at sg un
  refine ⟨List.nodup_cons.mpr ⟨fun e => (Nat.not_le_of_gt big) (bd _ e).2,nd⟩,
    by rw [List.length_cons,len],List.mem_cons_self,?_,sg,un,z,cap,att,spec.1,spec.2.1,
    spec.2.2,growth (by decide) hn (by omega)⟩
  intro s h
  rcases List.mem_cons.mp h with e|e
  · omega
  have := bd _ e
  omega

end Few

namespace Solo

def common : List Nat := image 143 offsets Counter.base ++ fixed
def game (n : Nat) := code (source n)

theorem base :
    common.Nodup ∧ common.length=45 ∧ 27213 ∈ common ∧
    ∀ s ∈ common, 0<s ∧ s≤27213 := by decide +kernel

theorem equality (n : Nat) :
    mem ((27456*n-17260) :: common) = lift (mem (Counter.moves n)) := by
  unfold lift
  rw [← rule_eq]
  have a : 143*Counter.extra n-100=27456*n-17260 := by
    unfold Counter.extra Counter.q Counter.offset
    omega
  simp only [Counter.moves,image,List.flatMap_cons,offsets,List.map_cons,List.map_nil,
    List.cons_append,List.nil_append,common,a]

theorem family (n : Nat) (hn : 2≤n) :
    Member PureExp.profile ((27456*n-17260) :: common)
      (game n) 46 6 47 (27456*n-17260) (27456*n*2^n) 27456 := by
  obtain ⟨nd,len,_,bd⟩ := base
  have big : 27213 < 27456*n-17260 := by omega
  obtain ⟨_,sg,un,z,cap,att,_,per⟩ :=
    general (T:=mem (Counter.moves n)) (Counter.positive hn) (contains_one n) (source_out hn)
  have spec := exact_transfer (u:=4) hn (by decide : 0<143) per
  rw [show 143*(192*n*2^n)=27456*n*2^n by rw [← Nat.mul_assoc,← Nat.mul_assoc]] at spec
  rw [← equality] at sg un
  refine ⟨List.nodup_cons.mpr ⟨fun e => (Nat.not_le_of_gt big) (bd _ e).2,nd⟩,
    by rw [List.length_cons,len],List.mem_cons_self,?_,sg,un,z,cap,att,spec.1,spec.2.1,
    spec.2.2,growth (by decide) hn (by omega)⟩
  intro s h
  rcases List.mem_cons.mp h with e|e
  · omega
  have := bd _ e
  omega

end Solo

namespace Four

def common : List Nat := image 104 offsets Counter.base ++ fixed
def game (n : Nat) := code (source n)

theorem base :
    common.Nodup ∧ common.length=79 ∧ 19845 ∈ common ∧
    ∀ s ∈ common, 0<s ∧ s≤19845 := by decide +kernel

theorem equality (n : Nat) :
    mem ((19968*n-12539) :: (19968*n-12499) :: common) =
      lift (mem (Counter.moves n)) := by
  unfold lift
  rw [← rule_eq]
  have a : 104*Counter.extra n-59=19968*n-12539 := by
    unfold Counter.extra Counter.q Counter.offset
    omega
  have b : 104*Counter.extra n-19=19968*n-12499 := by
    unfold Counter.extra Counter.q Counter.offset
    omega
  simp only [Counter.moves,image,List.flatMap_cons,offsets,List.map_cons,List.map_nil,
    List.cons_append,List.nil_append,common,a,b]

theorem family (n : Nat) (hn : 2≤n) :
    Member Four.profile ((19968*n-12539) :: (19968*n-12499) :: common)
      (game n) 81 6 90 (19968*n-12499) (19968*n*2^n) 19968 := by
  obtain ⟨nd,len,_,bd⟩ := base
  have order : 19845 < 19968*n-12539 ∧ 19968*n-12539 < 19968*n-12499 := by omega
  obtain ⟨_,sg,un,z,cap,att,_,per⟩ :=
    general (T:=mem (Counter.moves n)) (Counter.positive hn) (contains_one n) (source_out hn)
  have spec := exact_transfer (u:=26) hn (by decide : 0<104) per
  rw [show 104*(192*n*2^n)=19968*n*2^n by rw [← Nat.mul_assoc,← Nat.mul_assoc]] at spec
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

end Four

end Height13
