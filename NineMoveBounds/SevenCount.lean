import Phase
import Profiles

namespace PhaseCount
open PureGame PureGame.Rigidity Delay
set_option maxHeartbeats 1800000
variable {g : Nat → Nat} {X : List Nat} {i j n p M : Nat}

theorem heightBound (sg : IsSG (fun s => s ∈ X) g) (n : Nat) : g n ≤ X.length := by
  have sub : List.range (g n) ⊆ X.map (fun s => g (n-s)) := by
    intro v h
    obtain ⟨s,m,_,e⟩ := (sg n).2 v (List.mem_range.mp h)
    exact List.mem_map.mpr ⟨s,m,e⟩
  simpa using List.nodup_range.length_le_of_subset sub

theorem agree (sg : IsSG (fun s => s ∈ X) g) (pos : ∀ s ∈ X, 0<s ∧ s≤M)
    (lt : i<j) (w : ∀ k, k<M → g (i+k)=g (j+k)) : Tail g (j-i) := by
  have all (k : Nat) : g (i+k)=g (j+k) := by
    induction k using Nat.strongRecOn with
    | ind k ih =>
      by_cases small : k<M
      · exact w k small
      have eq (s : Nat) (m : s ∈ X) : g (i+k-s)=g (j+k-s) := by
        have := pos _ m
        rw [show i+k-s=i+(k-s) by omega,show j+k-s=j+(k-s) by omega]
        exact ih _ (by omega)
      rcases Nat.lt_trichotomy (g (i+k)) (g (j+k)) with a|a|a
      · obtain ⟨s,m,_,e⟩ := (sg _).2 _ a
        have := pos _ m
        exact False.elim ((sg _).1 s m (by omega) ((eq s m).trans e))
      · exact a
      obtain ⟨s,m,_,e⟩ := (sg _).2 _ a
      have := pos _ m
      exact False.elim ((sg _).1 s m (by omega) ((eq s m).symm.trans e))
  refine ⟨by omega,i,?_⟩
  intro k ge
  rw [show k+(j-i)=j+(k-i) by omega,← all,show i+(k-i)=k by omega]

theorem repeatCode (N : Nat) (f : Nat → Nat) (bd : ∀ i, f i<N) :
    ∃ i j, i<j ∧ j≤N ∧ f i=f j := by
  apply Classical.byContradiction
  intro bad
  have distinct := mapDistinct f (List.range (N+1)) List.nodup_range (by
    intro i a j b eq
    simp only [List.mem_range] at a b
    rcases Nat.lt_trichotomy i j with l|l|l
    · exact False.elim (bad ⟨i,j,l,by omega,eq⟩)
    · exact l
    exact False.elim (bad ⟨j,i,l,by omega,eq.symm⟩))
  have count := distinct.length_le_of_subset (l₂:=List.range N) (by
    intro y m
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp m
    exact List.mem_range.mpr (bd i))
  simp at count
  omega

noncomputable def pack (B : Nat) (f : Nat → Nat) (n : Nat) :=
  Nat.rec (motive:=fun _ => Nat) 0 (fun k x => f k+B*x) n

theorem packRange {B} (f : Nat → Nat) (h : ∀ i, f i<B) (n : Nat) :
    pack B f n < B^n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    change f n + B*pack B f n < _
    have le := Nat.mul_le_mul_left B (Nat.succ_le_of_lt ih)
    rw [Nat.mul_succ] at le
    rw [Nat.pow_succ,Nat.mul_comm (B^n)]
    have := h n
    omega

theorem packRead {B} (f h : Nat → Nat) (a : ∀ i, f i<B) (b : ∀ i, h i<B)
    (e : pack B f n=pack B h n) : ∀ i, i<n → f i=h i := by
  induction n with
  | zero => intro i v;omega
  | succ n ih =>
    change f n + B*pack B f n = h n + B*pack B h n at e
    have r := congrArg (fun z => z % B) e
    simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (a n),Nat.mod_eq_of_lt (b n)] at r
    have u := congrArg (fun z => z / B) e
    have p : 0<B := Nat.lt_of_le_of_lt (Nat.zero_le _) (a n)
    simp only [Nat.add_mul_div_left _ _ p,Nat.div_eq_of_lt (a n),Nat.div_eq_of_lt (b n),Nat.zero_add] at u
    intro i hi
    by_cases eq : i=n
    · exact eq.symm ▸ r
    exact ih u _ (by omega)

def row (g : Nat → Nat) (i : Nat) :=
  (g (13*i+6)-3) + 7*(g (13*i+8)-3) + 49*(g (13*i+10)-3) + 343*(g (13*i+12)-3)

def Palette7 (g : Nat → Nat) :=
  (∀ n, g n ≤ 9) ∧ ∀ n, min (g n) 4 ∈ P7 (n%13)

theorem rowBound (h : Palette7 g) (i : Nat) : row g i < 2401 := by
  have := h.1 (13*i+6)
  have := h.1 (13*i+8)
  have := h.1 (13*i+10)
  have := h.1 (13*i+12)
  unfold row
  omega

theorem rowRead (h : Palette7 g) (e : row g i=row g j) (k : Nat) (lt : k<13) :
    g (13*i+k)=g (13*j+k) := by
  have active (i k : Nat) (a : k=6 ∨ k=8 ∨ k=10 ∨ k=12) :
      3≤g (13*i+k) ∧ g (13*i+k)≤9 := by
    have z := h.2 (13*i+k)
    have o : (13*i+k)%13=k := by omega
    simp [o,P7,a] at z
    exact ⟨by omega,h.1 _⟩
  by_cases c : k=6 ∨ k=8 ∨ k=10 ∨ k=12
  · have := active i 6 (by decide)
    have := active i 8 (by decide)
    have := active i 10 (by decide)
    have := active i 12 (by decide)
    have := active j 6 (by decide)
    have := active j 8 (by decide)
    have := active j 10 (by decide)
    have := active j 12 (by decide)
    unfold row at e
    rcases c with rfl|rfl|rfl|rfl <;> omega
  have a := h.2 (13*i+k)
  have b := h.2 (13*j+k)
  simp [show (13*i+k)%13=k by omega,show (13*j+k)%13=k by omega,P7,c] at a b
  have tab : ∀ r : Fin 13, ¬(r.val=6 ∨ r.val=8 ∨ r.val=10 ∨ r.val=12) →
      get block7 r.val < 3 := by decide +kernel
  have z : get block7 k < 3 := tab ⟨k,lt⟩ c
  omega

theorem sevenState (sg : IsSG (fun s => s ∈ X) g) (pos : ∀ s ∈ X, 0<s ∧ s≤M)
    (h : Palette7 g) (l : Least g p) : p ≤ 13 * 2401^((M+12)/13) := by
  let L := (M+12)/13
  let f i k := row g (i+k)
  have digit (i k : Nat) : f i k < 2401 := rowBound h _
  obtain ⟨a,b,lt,le,e⟩ := repeatCode (2401^L) (fun i => pack 2401 (f i) L)
    (fun i => packRange _ (digit i) _)
  have tail : Tail g (13*b-13*a) := by
    apply agree sg pos (by omega)
    intro k u
    have line := packRead _ _ (digit a) (digit b) e (k/13) (by unfold L; omega)
    have hit : row g (a + k/13)=row g (b+k/13) := line
    have z := rowRead h hit (k%13) (by omega)
    rw [show 13*(a+k/13)+k%13=13*a+k by omega,show 13*(b+k/13)+k%13=13*b+k by omega] at z
    exact z
  exact Nat.le_trans (l.2 _ tail) (by unfold L at le;omega)

theorem nineSeven (sg : IsSG (fun s => s ∈ X) g) (pos : ∀ s ∈ X, 0<s ∧ s≤M)
    (len : X.length ≤ 9) (loss : Losses g 7) (l : Least g p) :
    p ≤ 13 * 2401^((M+12)/13) := by
  have hs : Positive (fun s => s ∈ X) := fun _ m => (pos _ m).1
  have hp : Pure (fun n => g n=0) 13 := by
    refine ⟨by decide,fun n => propext ?_⟩
    change g (n+13)=0 ↔ g n=0
    rw [loss,loss,Nat.add_mod_right]
  by_cases pure : Pure g 13
  · have t := l.2 13 ⟨pure.1,0,fun n _ => pure.2 n⟩
    have h : 0 < 2401^((M+12)/13) := Nat.pow_pos (by decide)
    omega
  rcases (boundary13_iff hs sg hp).mp pure with ⟨_,word,⟨A,ha,pr⟩,_⟩|⟨four,_⟩
  · have avoid : Avoids (fun s => s ∈ X) [0,1,6,7,12] :=
      (avoids_iff hs sg word (by decide +kernel)).mp hp
    have b := base7 ha pr avoid
    exact sevenState sg pos ⟨fun n => Nat.le_trans (heightBound sg n) len,
      palette (by decide) hs sg word b.1 b.2 (test7 A ha)⟩ l
  have u := (loss 7).mpr (by decide)
  have v := (four 7).mp u
  exact False.elim ((by decide : ¬(7%13=0 ∨ 7%13=1 ∨ 7%13=4)) v)

theorem sevenExponent (sg : IsSG (fun s => s ∈ X) g) (pos : ∀ s ∈ X, 0<s ∧ s≤M)
    (len : X.length ≤ 9) (loss : Losses g 7) (l : Least g p)
    {c : Nat} (hc : 0<c) (large : 209≤M) (exp : 2^M ≤ p^c) : 2≤c := by
  by_cases c2 : 2≤c
  · exact c2
  rw [show c=1 by omega,Nat.pow_one] at exp
  let L := (M+12)/13
  have h : 13 * 2401^L < 2^M := by
    calc
      _ ≤ 2^4 * (2^12)^L := Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) L)
      _ = 2^(4+12*L) := by rw [Nat.pow_add,Nat.pow_mul]
      _ < _ := Nat.pow_lt_pow_right (by decide) (by unfold L; omega)
  exact False.elim (Nat.not_lt_of_ge (Nat.le_trans exp (nineSeven sg pos len loss l)) h)

end PhaseCount
