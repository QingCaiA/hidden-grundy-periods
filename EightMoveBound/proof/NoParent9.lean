import Slope9
namespace Ninth.Five
open PureGame PureGame.Rigidity Delay Seven Oct
set_option maxHeartbeats 2600000
variable {S : Nat → Prop} {g : Nat → Nat} {a b r t p s n k : Nat}

def PairBack (S : Nat → Prop) (a r t : Nat) :=
  ∀ x, S x ↔ x∈ten ∨ x=13*a-4 ∨ x=13*r+2 ∨ x=13*t+2

theorem setup (small : ∀ x, x<13 → (S x ↔ x∈ten))
    (safe : Avoids S [0,1,6,7,12]) (sg : IsSG S g) (pu : Pure g p) :
    Board S g ∧ (∀ x∈ten, S x) := by
  have pos : Positive S := by
    intro x m;have := safe _ m;simp only [List.mem_cons,List.not_mem_nil] at this;omega
  refine ⟨makeBoard pos sg (A:=ten) (by decide) small safe pu,?_⟩
  exact fun x m => (small x (by simp [ten] at m;omega)).mpr m

/-- Only one back edge left. The longer wing cannot be inert. -/
theorem oneBack (tab : PairBack S a r t) (ha : 2≤a) (_hr : 0<r)
    (ht : 0<t) (off : t≠2*a) (lt : t<4*a) (sg : IsSG S g) (pu : Pure g p) : False := by
  have sm (x) (l : x<13) : S x ↔ x∈ten := by rw [tab];simp [ten];omega
  have sf : Avoids S [0,1,6,7,12] := by
    intro x h;have := (tab _).mp h;simp [ten] at this;simp;omega
  obtain ⟨D,sub⟩ := setup sm sf sg pu
  have one : Single S a := by
    intro x m h;have := (tab _).mp m;simp [ten] at this;omega
  have h9 : Nine S a := ⟨by omega,(tab _).mpr (.inr (.inl rfl)),
    fun x m h => Nat.le_of_eq (one x m (.inl h)).symm⟩
  have no4 (x) (m : S x) : x%13≠4 := by have := (tab _).mp m;simp [ten] at this;omega
  have eq := lockSide D h9 sub (.inr one) no4
  have m : S (13*t+2) := (tab _).mpr (.inr (.inr (.inr rfl)))
  have z := (arithmetic h9.1 (sf _ m)).mp ((expand D.pos sg h9 sub).mp eq _ m)
  rcases z with z|⟨u,h,d⟩|⟨u,h,_⟩
  · simp at z
  · have : u=t := by omega
    obtain ⟨l,e⟩ := d
    have low : 2≤l := by
      by_cases h : l≤1
      · rcases Nat.eq_zero_or_pos l with i|i
        · rw [i,Nat.mul_zero] at e;omega
        rw [show l=1 by omega,Nat.mul_one] at e;omega
      omega
    have := Nat.mul_le_mul_left (2*a) low
    omega
  omega

/-- Only one extra wing left. The second back edge hits the old
    two-colour phase no later than the wing can act. -/
theorem oneWing (tab : Pieces S ten a (13*r+2) (13*b-4))
    (ha : 2≤a) (ab : a<b) (ba : b<2*a) (lr : 2*a≤r)
    (sg : IsSG S g) (pu : Pure g p) : False := by
  have sm (x) (l : x<13) : S x ↔ x∈ten := by rw [tab];simp [ten];omega
  have sf : Avoids S [0,1,6,7,12] := by
    intro x h;have := (tab _).mp h;simp [ten] at this;simp;omega
  obtain ⟨D,sub⟩ := setup sm sf sg pu
  have h9 : Nine S a := by
    refine ⟨by omega,(tab _).mpr (.inr (.inl rfl)),?_⟩
    intro x m h;have := (tab _).mp m;simp [ten] at this;omega
  have thin : Thin S := by
    intro x y sx sy nx ny rx ry
    have h := (tab _).mp sx;have w := (tab _).mp sy;simp [ten] at h w;omega
  let j := 2*a-b
  have jl : j<a := by unfold j;omega
  have ph : phase a (j+b)=3 := by
    rw [show j+b=0+a+a by unfold j;omega,swap h9.1,swap h9.1,start h9.1]
  have ne : g≠Flip.g a := by
    intro e
    have m : S (13*b-4) := (tab _).mpr (.inr (.inr (.inr rfl)))
    have u := along sg m (show 13*j+10+(13*b-4)=13*(j+b)+6 by omega)
    rw [e,Seven.read a j 10 (by unfold Live;decide),Seven.read a (j+b) 6 (by unfold Live;decide),start jl,ph] at u
    exact u rfl
  obtain ⟨_,i,_,_,_,limit⟩ := lead D h9 sub thin tab (by unfold Wing;omega)
    (by unfold Back;omega) ne
  have z := (limit j jl).1 (by omega) (by rw [show (13*b-4)/13+1=b by omega];exact ph)
  unfold j at z
  omega

def rules (n k : Nat) :=
  [2,3,5,8,10,13*n-4,13*(n+k)-4,13*(2*n)+2,13*(2*n+k)+2]

/-- All nine single deletions, including the fixed small moves.
    No assumption that the smaller game uses the same Grundy word. -/
theorem noParent (hk : 0<k) (hn : 2*k≤n) (m : s∈rules n k)
    (del : ∀ x, S x ↔ x∈rules n k ∧ x≠s)
    (sg : IsSG S g) (loss : Losses g 7) (pu : Pure g p) : False := by
  have need (x) (hx : x<13) (h : x≠0 ∧ x≠1 ∧ x≠7) :
      ∃ r, r∈ten ∧ r≠s ∧ (r=x ∨ r+1=x ∨ r+7=x) := by
    have z : g x≠0 := by intro f;rw [loss] at f;omega
    obtain ⟨r,v,b,e⟩ := (sg x).2 0 (by omega)
    have d := (del _).mp v
    rw [loss] at e
    simp [rules] at d
    exact ⟨r,by simp [ten];omega,d.2,by omega⟩
  have req (x) (h : x∈ten) : x≠s := by
    simp [ten] at h
    rcases h with rfl|rfl|rfl|rfl|rfl
    · obtain ⟨r,e,f,w⟩ := need 11 (by decide) (by decide);simp [ten] at e;omega
    · obtain ⟨r,e,f,w⟩ := need 8 (by decide) (by decide);simp [ten] at e;omega
    · obtain ⟨r,e,f,w⟩ := need 6 (by decide) (by decide);simp [ten] at e;omega
    · obtain ⟨r,e,f,w⟩ := need 4 (by decide) (by decide);simp [ten] at e;omega
    obtain ⟨r,e,f,w⟩ := need 2 (by decide) (by decide);simp [ten] at e;omega
  have long : s=13*n-4 ∨ s=13*(n+k)-4 ∨ s=13*(2*n)+2 ∨ s=13*(2*n+k)+2 := by
    have h : s∉ten := fun x => req s x rfl
    simp [rules] at m;simp [ten] at h;omega
  rcases long with f|f|f|f
  · apply oneBack (a:=n+k) (r:=2*n) (t:=2*n+k) _ (by omega) (by omega) (by omega)
      (by omega) (by omega) sg pu
    intro x;rw [del];simp [rules,ten];omega
  · apply oneBack (a:=n) (r:=2*n) (t:=2*n+k) _ (by omega) (by omega) (by omega)
      (by omega) (by omega) sg pu
    intro x;rw [del];simp [rules,ten];omega
  · apply oneWing (a:=n) (b:=n+k) (r:=2*n+k) _ (by omega) (by omega) (by omega)
      (by omega) sg pu
    intro x;rw [del];simp [rules,ten];omega
  apply oneWing (a:=n) (b:=n+k) (r:=2*n) _ (by omega) (by omega) (by omega)
    (by omega) sg pu
  intro x;rw [del];simp [rules,ten];omega

end Ninth.Five
