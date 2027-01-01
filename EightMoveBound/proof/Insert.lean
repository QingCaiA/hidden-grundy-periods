import ZeroWall
import FiveLast
namespace Dly
open PureGame PureGame.Rigidity Delay
set_option maxHeartbeats 2400000
variable {S T : Nat → Prop} {g h : Nat → Nat} {a r b d s e t : Nat}

/-- A single moving step. The other moves can be an arbitrary bounded family. -/
def Extend (F : Nat → Prop) (s : Nat) (n : Nat) := F n ∨ n=s
def Flat (g : Nat → Nat) (t d s : Nat) :=
  ∀ i, t≤i → i+d<s → g (i+d)=g i

theorem matchAt {x y : Nat} (u : IsSG S g) (v : IsSG T h)
    (lr : ∀ k, S k → k≤x → ∃ j, T j ∧ j≤y ∧ g (x-k)=h (y-j))
    (rl : ∀ j, T j → j≤y → ∃ k, S k ∧ k≤x ∧ g (x-k)=h (y-j)) : g x=h y := by
  rcases Nat.lt_trichotomy (g x) (h y) with lt|eq|gt
  · obtain ⟨j,m,l,z⟩ := (v _).2 _ lt
    obtain ⟨k,n,o,w⟩ := rl j m l
    exact False.elim ((u _).1 k n o (w.trans z))
  · exact eq
  obtain ⟨k,m,l,z⟩ := (u _).2 _ gt
  obtain ⟨j,n,o,w⟩ := lr k m l
  exact False.elim ((v _).1 j n o (w.symm.trans z))

theorem beforeMove (p : Positive S) (u : IsSG S g) (v : IsSG T h)
    (same : ∀ j, j<s → (S j ↔ T j)) (i) (l : i<s) : g i=h i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    apply matchAt u v
    · intro k m o;have := p k m
      exact ⟨k,(same k (by omega)).mp m,o,ih _ (by omega) (by omega)⟩
    intro j m o;have w := (same j (by omega)).mpr m
    have := p j w
    exact ⟨j,w,o,ih _ (by omega) (by omega)⟩

theorem insertBlock {F : Nat → Prop} (ps : Positive S) (pt : Positive T)
    (u : IsSG S g) (v : IsSG T h)
    (old : ∀ m, S m ↔ Extend F s m) (next : ∀ m, T m ↔ Extend F (s+d) m)
    (small : ∀ m, F m → m≤d)
    (room : t+d+d≤s) (gap : 0<e) (length : t+d+e≤s)
    (flat : Flat g t d s) (pu : Pure g (s+e)) :
    Flat h t d (s+d) ∧ Pure h (s+d+e) ∧
    (∀ i, i<s → h i=g i) ∧ (∀ i, t≤i → i<s+e → h (i+d)=g i) := by
  have front : ∀ i, i<s → h i=g i := by
    apply beforeMove pt v u
    intro m ml;rw [next,old];simp [Extend,show m≠s+d by omega,show m≠s by omega]
  have moved (i) (l : t≤i) (b : i<s+e) : h (i+d)=g i := by
    induction i using Nat.strongRecOn with
    | ind i ih =>
      by_cases low : i+d<s
      · rw [front _ low,flat i l low]
      have link (m) (a : F m) : m≤i ∧ h (i+d-m)=g (i-m) := by
        have := small m a
        have := ps m ((old m).mpr (.inl a))
        rw [show i+d-m=i-m+d by omega]
        exact ⟨by omega,ih _ (by omega) (by omega) (by omega)⟩
      apply matchAt v u
      · intro m h0 l0
        rcases (next m).mp h0 with f|rfl
        · exact ⟨m,(old m).mpr (.inl f),link m f⟩
        exact ⟨s,(old _).mpr (.inr rfl),by omega,by rw [show i+d-(s+d)=i-s by omega,front _ (by omega)]⟩
      intro m h0 l0
      rcases (old m).mp h0 with f|q
      · exact ⟨m,(next m).mpr (.inl f),by omega,(link m f).2⟩
      subst m
      exact ⟨s+d,(next _).mpr (.inr rfl),by omega,by rw [show i+d-(s+d)=i-s by omega,front _ (by omega)]⟩
  refine ⟨fun i l w => (moved i l (by omega)).trans (front i (by omega)).symm,?_,front,moved⟩
  apply cyclic_pure pt v (by omega)
  intro i m ms
  let Q := s+d+e
  rw [← Nat.mod_add_mod i Q m]
  let j := i%Q
  have jl : j<Q := Nat.mod_lt _ (by unfold Q;omega)
  change h j≠h ((j+m)%Q)
  by_cases stop : j+m<Q
  · rw [Nat.mod_eq_of_lt stop];exact along v ms rfl
  have sm : m<Q := by
    rcases (next m).mp ms with z|rfl
    · have := small m z;unfold Q;omega
    unfold Q;omega
  rw [Nat.mod_eq_sub_mod (show Q≤j+m by omega),Nat.mod_eq_of_lt (show j+m-Q<Q by omega)]
  let k := j+m-Q
  change h j≠h k
  have kl : k<m := by unfold k;omega
  have total : j+m=k+(s+d+e) := by unfold k Q at *;omega
  unfold Q at jl
  rcases (next m).mp ms with z|rfl
  · have := small m z
    have off := along u ((old m).mpr (.inl z)) (x:=j-d) (y:=k+(s+e)) (by omega)
    rw [pu.2] at off
    rw [front k (by omega),←Nat.sub_add_cancel (by omega : d≤j),moved _ (by omega) (by omega)]
    exact off
  have l : j=k+e := by omega
  by_cases sm : k<t+d
  · rw [front k (by omega),front j (by omega)]
    have off := along u ((old s).mpr (.inr rfl)) (x:=j) (y:=k+(s+e)) (by omega)
    rwa [pu.2] at off
  have off := along u ((old s).mpr (.inr rfl)) (x:=j-d) (y:=k-d+(s+e)) (by omega)
  rw [pu.2] at off
  have mj := moved (j-d) (by omega) (by omega)
  have mk := moved (k-d) (by omega) (by omega)
  rw [Nat.sub_add_cancel (by omega : d≤j)] at mj
  rw [Nat.sub_add_cancel (by omega : d≤k)] at mk
  rw [mj,mk];exact off
end Dly
