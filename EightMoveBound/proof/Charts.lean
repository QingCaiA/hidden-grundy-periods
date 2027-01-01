import Schedule6
namespace ZSix
open Schedule
set_option maxHeartbeats 2600000

/-- Local coordinates. Each block has a+r+1 rows, or one fewer. -/
structure Chart (a r b : Nat) where
  m : Nat → Nat
  t : Nat → Nat
  range : ∀ i, t i≤1 ∧ m i+t i≤a+r ∧ m i≤i ∧ (i<a+r+1 → m i=i ∧ t i=0)
  lastBlock : ∀ i, t i=1 → 2≤r ∧ (r≤m i+1 → b≤i)
  near : ∀ i d, d≤a → d≤i →
    (d≤m i ∧ m (i-d)+d=m i ∧ t (i-d)=t i) ∨
    (m i<d ∧ m (i-d)+d+t (i-d)=m i+(a+r+1) ∧ t i+t (i-d)≤1)
  far : ∀ i, b≤i →
    (m i+t i<r → a≤m (i-b)) ∧
    (a≤m i → m (i-b)≤a) ∧
    (r≤m i+t i → m i+t i<a+r → m (i-b)<a ∨ m (i-b)+t (i-b)=a+r) ∧
    (t i=1 → r≤m i+1 → m (i-b)+r=m i+1) ∧
    (m i+t i=a+r → 0<m (i-b))
  returnPos : ∃ q, 0<q ∧ ∀ n, m (q*n)=0

variable {a r b : Nat}

def regular (pr : 0<r) (ra : r<a) (_rb : r<b)
    (hr : b%(a+r+1)=r+1 ∨ b%(a+r+1)=r) : Chart a r b where
  m i := i%(a+r+1)
  t _ := 0
  range i := by
    have := Nat.mod_lt i (show 0<a+r+1 by omega)
    exact ⟨by omega,by omega,Nat.mod_le _ _,fun h => ⟨Nat.mod_eq_of_lt h,rfl⟩⟩
  lastBlock _ bad := by contradiction
  near i d da di := by
    have := Nat.mod_lt (i-d) (show 0<a+r+1 by omega)
    have := Nat.mod_lt i (show 0<a+r+1 by omega)
    have := step (show d<a+r+1 by omega) i
    omega
  far i hi := by
    have e := move (L:=a+r+1) (by omega) hi
    have := Nat.mod_lt (i-b) (show 0<a+r+1 by omega)
    have := Nat.mod_lt i (show 0<a+r+1 by omega)
    omega
  returnPos := ⟨a+r+1,by omega,fun n => Nat.mul_mod_right _ _⟩

namespace Short
variable {i d : Nat}
def pos (a r b i : Nat) := i%(b+a+1)%(a+r+1)
def red (a r b i : Nat) := if b+1≤i%(b+a+1)+r then 1 else 0
theorem data (pr : 2≤r) (ra : r<a) (rb : r<b)
    (hr : b%(a+r+1)=r-1) (i) :
    let c := i%(b+a+1)
    let m := pos a r b i
    let t := red a r b i
    a+r+1≤b+1-r ∧ c<b+a+1 ∧ (c=i ∨ b+a+1≤i) ∧
    m≤c ∧ (c=m ∨ a+r+1≤c) ∧
    ((c+r≤b ∧ t=0 ∧ m≤a+r ∧ (c+a+2≤b+1-r ∨ c+a+r+1=b+1-r+m)) ∨
      (b+1≤c+r ∧ t=1 ∧ m<a+r ∧ c=b+1-r+m)) := by
  let L := a+r+1
  let k := b/L
  have h : r-1+L*k=b := by
    have v := Nat.mod_add_div b L
    change b%L=r-1 at hr
    rwa [hr] at v
  have hk : k>0 := by
      by_cases u : k=0
      · rw [u,Nat.mul_zero] at h;omega
      exact Nat.pos_of_ne_zero u
  have hl : L≤b+1-r := by
    have := Nat.le_mul_of_pos_right L hk;omega
  have p := Nat.mod_lt i (show 0<b+a+1 by omega)
  have u := early (n:=i) (L:=b+a+1)
  let c := i%(b+a+1)
  have small := Nat.mod_lt c (show 0<L by unfold L;omega)
  have ll := Nat.mod_le c L
  have eq := early (n:=c) (L:=L)
  change a+r+1≤b+1-r ∧ c<b+a+1 ∧ (c=i ∨ b+a+1≤i) ∧
    c%L≤c ∧ (c=c%L ∨ a+r+1≤c) ∧ _
  refine ⟨hl,p,Or.symm u,ll,(Or.symm eq).imp_left Eq.symm,?_⟩
  have same (n) (lo : L*n≤c) (hi : c<L*n+L) : c=L*n+c%L := by
    have rep : c=L*n+(c-L*n) := by omega
    have t := congrArg (fun x => x%L) rep
    rw [Nat.mul_add_mod,Nat.mod_eq_of_lt (by omega : c-L*n<L)] at t
    omega
  dsimp only [pos,red]
  by_cases t : c+r≤b
  · left
    rw [ite_eq_right (show ¬b+1≤i%(b+a+1)+r from by unfold c at t;omega)]
    refine ⟨t,rfl,by unfold c L at small;omega,?_⟩
    by_cases z : c+a+2≤b+1-r
    · exact .inl z
    right
    have dec : L*(k-1)+L=L*k := by rw [←Nat.mul_succ,show (k-1).succ=k by omega]
    have v := same (k-1) (by unfold L at *;omega) (by omega)
    unfold c L at *;omega
  right
  rw [ite_eq_left (show b+1≤i%(b+a+1)+r from by unfold c at t;omega)]
  have v := same k (by omega) (by unfold c L at *;omega)
  unfold c L at *;omega
theorem walk {x y d l : Nat} (e : x+d=y) (h : d<l) :
    x%l+d=y%l ∨ x%l+d=y%l+l := by
  have f := step h y
  rw [show y-d=x by omega] at f
  exact f.resolve_left (by omega)
def chart (pr : 2≤r) (ra : r<a) (rb : r<b)
    (hr : b%(a+r+1)=r-1) : Chart a r b where
  m := pos a r b
  t := red a r b
  range i := by
    have e := data pr ra rb hr i
    dsimp only at e
    omega
  lastBlock i hi := by
    have e := data pr ra rb hr i
    dsimp only at e;omega
  near i d da di := by
    have e := data pr ra rb hr i
    have f := data pr ra rb hr (i-d)
    dsimp only at e f
    have j := move (L:=b+a+1) (by omega) di
    rw [Nat.mod_eq_of_lt (show d<b+a+1 by omega)] at j
    rcases j with j|j
    · have k := walk j (show d<a+r+1 by omega)
      change pos a r b (i-d)+d=pos a r b i ∨ pos a r b (i-d)+d=pos a r b i+(a+r+1) at k
      omega
    omega
  far i hi := by
    have e := data pr ra rb hr i
    have f := data pr ra rb hr (i-b)
    dsimp only at e f
    have j := move (L:=b+a+1) (by omega) hi
    rw [Nat.mod_eq_of_lt (show b<b+a+1 by omega)] at j
    rcases j with j|j
    · omega
    have k := walk (show i%(b+a+1)+(a+1)=(i-b)%(b+a+1) by omega)
      (show a+1<a+r+1 by omega)
    change pos a r b i+(a+1)=pos a r b (i-b) ∨
      pos a r b i+(a+1)=pos a r b (i-b)+(a+r+1) at k
    omega
  returnPos := ⟨b+a+1,by omega,fun n => by unfold pos;rw [Nat.mul_mod_right,Nat.zero_mod]⟩
end Short
end ZSix
