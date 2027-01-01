import StripGap
namespace StripGap
open PureGame Delay
set_option maxHeartbeats 2000000
variable {a k r i p j : Nat} {g : Nat → Nat}

theorem conflict (D : Rows g a k r) (h : a+r+2*k≤i)
    (h1 : z g (i+r-k)) (h2 : y g (i+r)) (h3 : w g (i+r))
    (h4 : z g (i+r+k)) (h5 : z g (i+k)) (h6 : w g (i+r+k-a)) : False := by
  have f1 := (D.Z _).mp h1
  have f2 := (D.Y _).mp h2
  have f3 := (D.W _).mp h3
  have f4 := (D.Z _).mp h4
  have f5 := (D.Z _).mp h5
  have f6 := (D.W _).mp h6
  have yi : ¬y g i := fun e => f4 (.inr (.inr ⟨by omega,by rwa [show i+r+k-(r+k)=i by omega]⟩))
  have yk : ¬y g (i-k) := fun e => f1 (.inr (.inl ⟨by omega,by rwa [show i+r-k-r=i-k by omega]⟩))
  have xi : ¬x g i := fun e => f2 (.inr (.inl ⟨by omega,by rwa [Nat.add_sub_cancel]⟩))
  have xk : ¬x g (i-k) := fun e => f2 (.inr (.inr (.inl
    ⟨by omega,by rwa [show i+r-(r+k)=i-k by omega]⟩)))
  have zi : ¬z g i := fun e => f3 (.inr (.inl ⟨by omega,by rwa [Nat.add_sub_cancel]⟩))
  have yr : ¬y g (i-r) := fun e => f5 (.inr (.inr ⟨by omega,by rwa [show i+k-(r+k)=i-r by omega]⟩))
  have za : ¬z g (i-a) := fun e => f6 (.inr (.inr ⟨by omega,by
    rwa [show i+r+k-a-(r+k)=i-a by omega]⟩))
  have ys : y g (i-(r+k)) := by
    by_cases y : y g (i-(r+k))
    · exact y
    exact False.elim (zi ((D.Z i).mpr (by grind only)))
  have xs : ¬x g (i-(r+k)) := fun e => (D.Y _).mp ys (.inl e)
  have zb : z g (i-(a+k)) := by
    by_cases z : z g (i-(a+k))
    · exact z
    exact False.elim (xi ((D.X i).mpr (by grind only)))
  have wb : ¬w g (i-(a+k)) := fun e => (D.W _).mp e (.inl zb)
  by_cases e : z g (i-(r+k)-(a+k))
  · have u : ¬x g (i-k-(r+k)) := fun t => (D.X _).mp t
      (.inl ⟨by omega,by rwa [show i-k-(r+k)-a=i-(r+k)-(a+k) by omega]⟩)
    have v : ¬w g (i-k-(a+k)) := fun t => (D.W _).mp t
      (.inr (.inl ⟨by omega,by rwa [show i-k-(a+k)-r=i-(r+k)-(a+k) by omega]⟩))
    apply yk
    rw [D.Y,show i-k-r=i-(r+k) by omega,show i-k-a=i-(a+k) by omega]
    grind only
  have d : z g (i-(r+k)-a) := by
    by_cases t : z g (i-(r+k)-a)
    · exact t
    exact False.elim (xs ((D.X _).mpr (by grind only)))
  have u : ¬x g (i-r) := fun t => (D.X _).mp t
    (.inr ⟨by omega,by rwa [show i-r-(a+k)=i-(r+k)-a by omega]⟩)
  have v : ¬w g (i-a) := fun t => (D.W _).mp t
    (.inr (.inr ⟨by omega,by rwa [show i-a-(r+k)=i-(r+k)-a by omega]⟩))
  apply yi
  rw [D.Y]
  grind only

theorem front (D : Rows g a k r) (h : i<a) (ar : a<r) : x g i ∧ ¬y g i ∧ z g i ∧ ¬w g i := by
  have f := D.X i
  have t := D.Y i
  have s := D.Z i
  have u := D.W i
  grind only

theorem next (D : Rows g a k r) (l : a≤i) (h : i<2*a) (lt : i<r) : y g i ∧ w g i := by
  have u := front D (i:=i-a) (by omega) (by omega)
  have v (t : a+k≤i) : ¬w g (i-(a+k)) := (front D (by omega) (by omega)).2.2.2
  have f := D.X i
  have b := D.Y i
  have s := D.Z i
  have e := D.W i
  grind only

theorem last (D : Rows g a k r) (h : j<a) (l : j<k) (ar : a<r) : z g (j+r) := by
  have c := front D h ar
  have u : ¬y g (j+r) := fun e => (D.Y _).mp e (.inr (.inl
    ⟨by omega,by rw [Nat.add_sub_cancel];exact c.1⟩))
  rw [D.Z,Nat.add_sub_cancel]
  grind only

theorem barrier (ha : 0<a) (hk : 0<k) (hr : 0<r)
    (sg : IsSG (rule a k r) g) (pu : Pure g p)
    (jk : j<k) (ja : j<a) (small : 2*a≤j+r) (top : j+r<3*a)
    (left : 2*k≤j+r) (right : j+r<a+2*k) (lo : a+k≤j+r) (hi : j+r<2*a+k) : False := by
  have D := data ha hk hr sg pu
  let m := p*(a+r+3*k)
  let l := j+m-k
  have b : a+r+3*k≤m := Nat.le_mul_of_pos_left _ pu.1
  have rep (i c : Nat) : g (13*(i+m)+c)=g (13*i+c) := by
    have t := times (show From g p 0 from fun n _ => pu.2 n) ((a+r+3*k)*13) (13*i+c) (by omega)
    unfold m
    rw [Nat.mul_comm 13 (i+p*(a+r+3*k)),Nat.add_mul,Nat.mul_assoc]
    rw [Nat.mul_comm i 13,Nat.add_right_comm]
    exact t
  have e1 := (front D (i:=j+r-2*k) (by omega) (by omega)).2.2.1
  have e2 := next D (i:=j+r-k) (by omega) (by omega) (by omega)
  have e3 := last D ja jk (by omega)
  have e4 := (front D ja (by omega)).2.2.1
  have e5 := (next D (i:=j+r-a) (by omega) (by omega) (by omega)).2
  apply conflict D (i:=l) (by unfold l;omega)
  · unfold z
    rw [show l+r-k=j+r-2*k+m by unfold l;omega,rep];exact e1
  · unfold y
    rw [show l+r=j+r-k+m by unfold l;omega,rep];exact e2.1
  · unfold w
    rw [show l+r=j+r-k+m by unfold l;omega,rep];exact e2.2
  · unfold z
    rw [show l+r+k=j+r+m by unfold l;omega,rep];exact e3
  · unfold z
    rw [show l+k=j+m by unfold l;omega,rep];exact e4
  unfold w
  rw [show l+r+k-a=j+r-a+m by unfold l;omega,rep];exact e5

theorem middle (ha : 0<a) (l : a<2*k) (h : 2*k<3*a)
    (sg : IsSG (rule a k (2*a)) g) : ¬∃ p, Pure g p := by
  rintro ⟨p,pu⟩
  exact barrier (j:=2*k-2*a) ha (by omega) (by omega) sg pu
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
end StripGap
