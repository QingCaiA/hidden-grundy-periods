import StarPair
noncomputable section
namespace FirstMask
open PureGame Delay Seven ZSix Residual
set_option maxHeartbeats 3000000
variable {S : Nat → Prop} {g : Nat → Nat} {a r b i j d : Nat}
abbrev Row (S g a r b) := PlusTwo S g a r b (13*b-4)
abbrev x (g : Nat → Nat) (i : Nat) := X g i=3

theorem middle {u v w : Nat} (pa : 0<a) (l : u≤v) (h : v≤w) (m : w<u+a)
    (f : phase a u=phase a w) : phase a v=phase a u := by
  have l1 := Nat.div_le_div_right (c:=a) l
  have h1 := Nat.div_le_div_right (c:=a) h
  have k := Nat.div_le_div_right (c:=a) (Nat.le_of_lt m)
  rw [Nat.add_div_right _ pa] at k
  unfold phase at *
  split at f <;> split at f <;> split <;> omega

theorem gap {u k h : Nat} (pd : 0<d) (da : d≤a) (du : a<u) (dk : d≤k) (ku : k<u)
    (edge : d<a → phase a (u-d-1)≠h)
    (clear : ∀ t, k≤t → t<k+a → t<u → phase a t=h) :
    phase a (k-d)≠h := by
  intro e
  have f := swap (by omega : 0<a) (k-d)
  have le : u≤k-d+a := by
    by_cases b : k-d+a<u
    · have := clear (k-d+a) (by omega) (by omega) b;omega
    omega
  apply edge (by omega)
  by_cases l : k≤u-d-1
  · exact clear _ l (by omega) (by omega)
  have v := clear k (by omega) (by omega) ku
  exact (middle (by omega : 0<a) (by omega : k-d≤u-d-1) (by omega : u-d-1≤k)
    (by omega) (e.trans v.symm)).trans e

theorem lastD (_pa : 0<a) (_ar : a<r) (h : ∃ d, 0<d ∧ d≤a ∧ phase a (r-d)=3) :
    ∃ d, 0<d ∧ d≤a ∧ phase a (r-d)=3 ∧ (d<a → phase a (r-d-1)=4) := by
  obtain ⟨d,p,l,t⟩ := h
  suffices ∀ n d, a-d=n → 0<d → d≤a → phase a (r-d)=3 →
      ∃ c, 0<c ∧ c≤a ∧ phase a (r-c)=3 ∧ (c<a → phase a (r-c-1)=4) from
    this _ d rfl p l t
  intro n
  induction n with
  | zero => intro i e u v k;exact ⟨i,u,v,k,by omega⟩
  | succ n ih =>
    intro i e u v k
    rcases bits a (r-i-1) with f|f
    · apply ih (i+1) (by omega) (by omega) (by omega)
      rwa [show r-(i+1)=r-i-1 by omega]
    exact ⟨i,u,v,k,fun _ => f⟩

variable (D : Row S g a r b)
include D

theorem existsD (ar : a<r) :
    ∃ d, 0<d ∧ d≤a ∧ phase a (r-d)=3 ∧ (d<a → phase a (r-d-1)=4) := by
  have pa := D.ha.1
  apply lastD pa ar
  obtain ⟨i,hi,t,_,_⟩ := D.lead.2
  have h := t (by omega)
  rw [show (13*r+2)/13=r by omega] at h
  have s := swap pa (r-(a-i))
  rw [show r-(a-i)+a=i+r by omega] at s
  exact ⟨a-i,by omega,by omega,by omega⟩

theorem prior (ar : a<r) (pd : 0<d) (da : d≤a) (ph : phase a (r-d)=3)
    (le : a+d≤b) (pos : a+d≤r ∨ a+d+r≤b) :
    ¬ y g (b-a-d) := by
  intro h
  have pa := D.ha.1
  have ab := D.hb
  have t := D.parityY (i:=b-a-d) (by omega)
  have v := t.mp h
  obtain ⟨p,hp⟩ := D.cycle
  let n := p*(a+r+b)
  have big : a+r+b≤n := Nat.le_mul_of_pos_left _ hp.1
  have cp (i c) : g (13*(n+i)+c)=g (13*i+c) := by
    unfold n
    rw [Nat.mul_add,Nat.add_assoc,Nat.add_comm,←Nat.mul_assoc,Nat.mul_comm 13 p,Nat.mul_assoc]
    exact times (show From g p 0 from fun i _ => hp.2 i) _ _ (by omega)
  have fr := D.earlyWord (i:=r-d) (by omega)
  rw [ph] at fr
  have xx := (before D.toBoard D.ha (i:=a-d) (by omega)).1
  have u := D.right D.su (i:=n-d) (j:=n+(r-d)) (by omega)
  have s := D.nine D.ha (i:=n-d) (j:=n+(a-d)) (by omega)
  have k := D.back (i:=n-d-a) (j:=n+(b-a-d)) (by omega)
  unfold X Y Z W at u s k
  rw [cp,cp,cp] at u
  rw [cp,cp] at s
  rw [cp,cp] at k
  have y4 : Y g (n-d)=4 := by
    have l := D.line (n-d)
    have c3 := D.getZ (i:=n-d) (Nat.le_refl 3)
    have c4 := D.getZ (i:=n-d) (k:=4) (by decide)
    unfold X Y Z W at *
    omega
  have q := D.nine D.ha (i:=n-d-a) (j:=n-d) (by omega)
  have w := D.line (n-d-a)
  have l := D.getW (i:=n-d-a) (Nat.le_refl 3)
  have m := D.getW (i:=n-d-a) (k:=4) (by decide)
  have pair : Z g (n-d-a)=3 ∧ Z g (n-d-a-r)=4 := by
    unfold y at h
    unfold X Y Z W at *
    omega
  rcases pos with pos|pos
  · have f := D.earlyWord (i:=r-d-a) (by omega)
    have p' := swap pa (r-d-a)
    rw [show r-d-a+a=r-d by omega] at p'
    have e := (D.right D.su (i:=n-d-a) (j:=n+(r-d-a)) (by omega)).2.2
    unfold W at e;rw [cp] at e
    unfold Z W at *
    omega
  have z := D.shifted (i:=b-a-d-r) (by omega)
  rw [show b-a-d-r+r=b-a-d by omega] at z
  have e := (D.back (i:=n-d-a-r) (j:=n+(b-a-d-r)) (by omega)).1
  unfold X at e;rw [cp] at e
  unfold Z X at *
  omega

theorem half (hi : i<b) (lt : j<a+r) (m : i%(2*(a+r))=j) :
    y g i ↔ j<r ∧ phase a j=4 := by
  have u := D.reduceMod hi
  have l := Nat.mod_le i (2*(a+r))
  rw [m] at u l
  rw [show y g i ↔ X g i=4 ∧ Z g i=4 from D.parityY hi]
  have v := D.block (i:=j) (by omega) lt
  split at v <;> omega

theorem other (hi : i<b) (lt : j<a+r) (m : i%(2*(a+r))=j+(a+r)) :
    y g i ↔ phase a j=3 := by
  have u := D.reduceMod hi
  have l := Nat.mod_le i (2*(a+r))
  rw [m,← Nat.add_assoc] at u l
  rw [show y g i ↔ X g i=4 ∧ Z g i=4 from D.parityY hi]
  have v := D.block (i:=j) (by omega) lt
  have w := D.anti (i:=j) (by omega)
  split at v <;> omega

theorem free (hi : i<b) (lo : b≤i+a) : ¬y g i := by
  have := D.firstWindow rfl hi lo
  have k := D.parityY hi
  unfold y
  omega
end FirstMask
