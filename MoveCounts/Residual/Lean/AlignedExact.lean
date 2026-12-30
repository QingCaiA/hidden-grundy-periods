import Rotate
namespace Aligned8
open PureGame PureGame.Rigidity Delay Seven Oct
set_option maxHeartbeats 3200000
variable {S : Nat → Prop} {g : Nat → Nat} {a b p : Nat}

theorem board (R : rule S a b) (sg : IsSG S g) :
    Board S g ∧ Nine S a ∧ (∀ s ∈ ten, S s) ∧ Losses g 7 := by
  obtain ⟨pos,⟨A,ch,pref⟩,sf⟩ := basic R
  have ha := R.1
  have hb := R.2.1
  have nine : Nine S a := by
    refine ⟨ha,(R.2.2 _).mpr (.inr (.inl rfl)),?_⟩
    intro t st residue
    have := (R.2.2 t).mp st
    simp [ten] at this
    omega
  refine ⟨makeBoard pos sg ch pref sf (period R sg),nine,
    fun s h => (R.2.2 _).mpr (.inl h),?_⟩
  have h := (classify13 pos sg).mpr (.inl ⟨⟨A,ch,pref⟩,sf,_,nine.2.1,.inr (by omega)⟩)
  rcases boundary13 pos sg h.1 h.2 with ⟨z,_⟩|⟨_,no⟩
  · exact z
  have three : S 3 := (R.2.2 _).mpr (.inl (by decide))
  exact False.elim ((show 3∉choice4 by decide) ((no 3 (by decide)).mp three))

theorem prefixBound (R : rule S a b) (B : Frame S g)
    (n : Nat) (col : n%13=6) (lim : n<13*(a+2*b)) : g n ≤ 4 := by
  have ha := R.1
  have hb := R.2.1
  apply Nat.le_of_not_gt
  intro gt
  by_cases before : n<13*(a+b)
  · have same (v : Nat) (hv : v=3 ∨ v=4) : g (n-(13*a-4))=v := by
      obtain ⟨m,s,eq,h,opts⟩ := liveStep R B (show 3 ≤ v by omega) (by omega : v<g n)
      rwa [show n-(13*a-4)=m by omega]
    have := same 3 (.inl rfl)
    have := same 4 (.inr rfl)
    omega
  let i := n-(13*(a+b)-2)
  have ci : i%13=8 := by unfold i; omega
  have sm : i<13*b := by unfold i; omega
  have m := rotate R B i (by unfold primary; omega)
  rw [show i+turn a b i=n by unfold turn;rw [ite_eq_right (by omega)];unfold i;omega] at m
  have same (v : Nat) (hv : v=3 ∨ v=4) : g (i-2)=v := by
    obtain ⟨l,s,e,h,opts⟩ := liveStep R B (show 3 ≤ v by omega) (by omega : v<g i)
    by_cases eq : s=2
    · rwa [show i-2=l by omega]
    have aux : l%13=12 := by omega
    rw [show i-2=l+(13*a-6) by omega,copy12 R B aux,h]
  have := same 3 (.inl rfl)
  have := same 4 (.inr rfl)
  omega

theorem smallImplies (R : rule S a b) (sg : IsSG S g) (pu : Pure g p)
    (short : 2*p ≤ 13*(2*a+3*b)) : 2*a ∣ b := by
  have ha := R.1
  have hb := R.2.1
  obtain ⟨B,na,_,loss⟩ := board R sg
  have F : Frame S g := ⟨sg,B.high⟩
  have zero (i : Nat) : g (i+p)=0 ↔ g i=0 := by rw [pu.2]
  have l0 := (loss p).mp ((show g p=0 ↔ g 0=0 by simpa using zero 0).mpr
    ((loss 0).mpr (.inl rfl)))
  have l1 := (loss (1+p)).mp ((zero 1).mpr ((loss 1).mpr (.inr (.inl rfl))))
  have div : 13 ∣ p := Nat.dvd_of_mod_eq_zero (by omega)
  have xs (n : Nat) (col : n%13=6) : g n≤4 := by
    have pp := Nat.mod_lt n pu.1
    have cc : n%p%13=6 := by rw [Nat.mod_mod_of_dvd n div,col]
    rw [← pure_mod pu n]
    exact prefixBound R F _ cc (by omega)
  have bit (i r : Nat) (live : r=6 ∨ r=8 ∨ r=10) :
      g (13*i+r)=3 ∨ g (13*i+r)=4 := by
    have hi : 3≤g (13*i+r) := (B.high _).mpr (by unfold Live;omega)
    have yi (m : Nat) (eq : m%13=8) : g m ≤ 4 := by
      rw [← rotate R F m (by unfold primary;omega)]
      exact xs _ (by unfold turn;split <;> omega)
    have cap : g (13*i+r)≤4 := by
      rcases live with rfl|rfl|rfl
      · exact xs _ (by omega)
      · exact yi _ (by omega)
      rw [← rotate R F (13*i+10) (by unfold primary;omega)]
      exact yi _ (by unfold turn;split <;> omega)
    omega
  have two (i) : g (13*i+6) ≠ g (13*i+8) := along sg B.two (by omega)
  have equ (i) : g (13*i+6)=g (13*i+10) := by
    have ne : g (13*i+8) ≠ g (13*i+10) := along sg B.two (by omega)
    have := two i
    have := bit i 6 (by decide)
    have := bit i 8 (by decide)
    have := bit i 10 (by decide)
    omega
  have phases (i) : g (13*i+6)=phase a i := by
    induction i using Nat.strongRecOn with
    | ind i ih =>
      by_cases early : i<a
      · exact (before B na early).1.trans (start early).symm
      have ne : g (13*(i-a)+10)≠g (13*i+6) := along sg na.2.1 (by omega)
      rw [← equ,ih _ (by omega)] at ne
      have e := swap ha (i-a)
      rw [Nat.sub_add_cancel (by omega : a≤i)] at e
      have := bits a (i-a)
      have := bit i 6 (by decide)
      omega
  apply (phaseShift ha).mp
  intro i
  have step : S (13*b+2) := (R.2.2 _).mpr (.inr (.inr (.inl rfl)))
  have u : g (13*i+6) ≠ g (13*(i+b)+8) := along sg step (by omega)
  have := two (i+b)
  have := bit i 6 (by decide)
  have := bit (i+b) 6 (by decide)
  have := bit (i+b) 8 (by decide)
  rw [← phases,← phases]
  omega

theorem dividesCase (R : rule S a b) (sg : IsSG S g) (ok : 2*a ∣ b) : g=Flip.g a := by
  obtain ⟨B,na,sub,_⟩ := board R sg
  have ha := R.1
  apply Classical.byContradiction
  intro bad
  obtain ⟨x,y,t,st,xy,nt,ns,eq,_⟩ := first B na sub bad
  have fit : Fits a t := by
    rcases (R.2.2 t).mp st with l|l|l|l
    · contradiction
    · contradiction
    · exact .inr (.inl ⟨b,.inl l,ok⟩)
    have sum : 2*a ∣ (a+b)+a := by
      rw [show a+b+a=2*a+b by omega]
      exact Nat.dvd_add (Nat.dvd_refl _) ok
    exact .inr (.inr ⟨a+b,.inr (by omega),sum⟩)
  exact cleanAll ha ((arithmetic ha (B.safe t st)).mpr fit) x (by rwa [xy])

theorem leastExists {d : Nat} (hd : Tail g d) : ∃ j, Least g j := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    by_cases t : ∃ j, j<d ∧ Tail g j
    · obtain ⟨j,lt,per⟩ := t
      exact ih j lt per
    exact ⟨d,hd,fun x e => Nat.le_of_not_gt fun l => t ⟨x,l,e⟩⟩

theorem formula (R : rule S a b) (sg : IsSG S g) :
    Losses g 7 ∧ Spec g (if 2*a ∣ b then 26*a else 13*(2*a+3*b)) 0 := by
  refine ⟨(board R sg).2.2.2,?_⟩
  split
  next dvd =>
    rw [dividesCase R sg dvd]
    exact Flip.spec R.1
  next no =>
    have q := period R sg
    obtain ⟨p,l⟩ := leastExists (asTail q)
    obtain ⟨hp,N,h⟩ := l.1
    have pu : Pure g p := ⟨hp,fun n => pull
      (show From g (13*(2*a+3*b)) 0 from fun i _ => q.2 i) q.1 (show From g p N from h) n (by omega)⟩
    obtain ⟨k,eq⟩ := divides l (asTail q)
    have one : k=1 := by
      by_cases bnd : 2≤k
      · have sm : 2*p≤13*(2*a+3*b) := by
          rw [eq,Nat.mul_comm 2];exact Nat.mul_le_mul_left p bnd
        exact False.elim (no (smallImplies R sg pu sm))
      have pos := q.1
      by_cases z : k=0
      · rw [z,Nat.mul_zero] at eq;omega
      omega
    rw [one,Nat.mul_one] at eq
    exact spec_zero q (by rwa [eq])

end Aligned8
