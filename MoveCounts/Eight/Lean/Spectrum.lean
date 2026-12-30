import Thirteen
import Height
import PureGame.Other
namespace Delay
open PureGame

def Spec (g : Nat → Nat) (p a : Nat) :=
  Least g p ∧ From g p a ∧ (0<a → g (a-1+p) ≠ g (a-1))

theorem times {f : Nat → Nat} {d a} (hd : From f d a) (k : Nat) :
    From f (d*k) a := by
  induction k with
  | zero => simp [From]
  | succ k ih =>
    intro n hn
    rw [Nat.mul_succ,← Nat.add_assoc,hd _ (by omega),ih _ hn]

theorem pull {f : Nat → Nat} {d a p b} (hd : From f d a) (pos : 0<d)
    (hp : From f p b) : From f p a := by
  intro n hn
  have m := times hd b
  have := Nat.le_mul_of_pos_left b pos
  rw [← m (n+p) (by omega), show n+p+d*b=n+d*b+p by omega,hp _ (by omega),m _ hn]

theorem divides {f : Nat → Nat} {p d} (l : Least f p) (t : Tail f d) : p ∣ d := by
  obtain ⟨pos,m,hm⟩ := l.1
  obtain ⟨_,n,hn⟩ := t
  apply Nat.dvd_of_mod_eq_zero
  by_cases e : d%p=0
  · exact e
  have le := l.2 (d%p) ⟨Nat.pos_of_ne_zero e,m+n,by
    intro x hx
    have k := times (show From f p m from hm) (d/p)
    rw [← k (x+d%p) (by omega),Nat.add_assoc,Nat.mod_add_div,hn _ (by omega)]⟩
  exact False.elim ((Nat.not_le_of_lt (Nat.mod_lt _ pos)) le)

theorem exact_shifts {g p a} (s : Spec g p a) (d N) :
    (0<d ∧ From g d N) ↔ (0<d ∧ p ∣ d ∧ a≤N) := by
  constructor
  · rintro ⟨pos,h⟩
    refine ⟨pos,divides s.1 ⟨pos,N,h⟩,?_⟩
    by_cases e : a≤N
    · exact e
    exact False.elim (s.2.2 (by omega) (pull h pos s.2.1 (a-1) (by omega)))
  · rintro ⟨pos,⟨k,rfl⟩,e⟩
    exact ⟨pos,fun n hn => times s.2.1 k n (by omega)⟩

theorem spec_zero {g : Nat → Nat} {p} (h : Pure g p) (l : Least g p) : Spec g p 0 :=
  ⟨l,fun n _ => h.2 n,by omega⟩

theorem small_spec {g : Nat → Nat} {a p}
    (l : Least (fun n => g n=0) p) (f : From g p a) (e : 0<a → g (a-1+p) ≠ g (a-1)) :
    Spec g p a := by
  refine ⟨⟨⟨l.1.1,a,f⟩,?_⟩,f,e⟩
  rintro d ⟨pos,n,h⟩
  exact l.2 _ ⟨pos,n,fun i hi => congrArg (fun x => x=0) (h i hi)⟩

theorem five_spec (l : Least (fun n => fiveValue n=0) 13) : Spec fiveValue 13 6 := by
  apply small_spec l
  · intro n hn
    simp [fiveValue,show n≠5 by omega,show n+13≠5 by omega]
  intro _
  decide +kernel

namespace Stop10
theorem shape {k} (hk : 0<k) (i) : label w k i = if i<k then 1 else 2 := by
  simp [label,w,Nat.div_eq_zero_iff_lt hk]

theorem spec {k} (hk : 0<k) (l : Least (fun n => g k n=0) 13) :
    Spec (g k) 13 (13*k) := by
  apply small_spec l
  · intro n hn
    unfold g eval
    rw [shape hk,shape hk,ite_eq_right (by omega),ite_eq_right (by omega),Nat.add_mod_right]
  intro _
  unfold g eval
  rw [shape hk,shape hk,ite_eq_right (by omega),ite_eq_left (by omega),
      show (13*k-1+13)%13=12 by omega,show (13*k-1)%13=12 by omega]
  decide +kernel
end Stop10

namespace Pulse
theorem shape {k} (hk : 0<k) (i) :
    label w k i = if i<k then 1 else if i=k then 2 else 3 := by
  have only : i/k=1 ∧ i%k=0 ↔ i=k := by
    constructor
    · rintro ⟨q,r⟩
      have t := Nat.mod_add_div i k
      rw [q,r,Nat.mul_one,Nat.zero_add] at t
      exact t.symm
    rintro rfl
    exact ⟨Nat.div_self hk,Nat.mod_self _⟩
  simp [label,w,Nat.div_eq_zero_iff_lt hk,only]

theorem spec {k} (hk : 0<k) (l : Least (fun n => g k n=0) 13) :
    Spec (g k) 13 (13*k+9) := by
  apply small_spec l
  · intro n hn
    unfold g eval
    rw [shape hk,shape hk,ite_eq_right (by omega),ite_eq_right (by omega),
        ite_eq_right (by omega),Nat.add_mod_right]
    split
    · exact (show ∀ r : Fin 13, 9≤r.val → V 3 r.val=V 2 r.val by decide +kernel)
        ⟨n%13,by omega⟩ (by change 9≤n%13;omega)
    rfl
  intro _
  unfold g eval
  rw [shape hk,shape hk,ite_eq_right (by omega),ite_eq_right (by omega),
      ite_eq_right (by omega),ite_eq_left (by omega),
      show (13*k+9-1+13)%13=8 by omega,show (13*k+9-1)%13=8 by omega]
  decide +kernel
end Pulse

namespace Flip
theorem pure {k} (hk : 0<k) : Pure (g k) (26*k) := by
  have t := (family (by decide) (by decide) (by decide) (by decide) live period sample check hk).2
  rw [show 13*(k*2)=26*k by omega] at t
  exact ⟨by omega,fun n => t n (by omega)⟩

theorem mark {k} (hk : 0<k) {i} (hi : i<2*k) :
    g k (13*i+6) = if i<k then 3 else 4 := by
  unfold g
  rw [index _ _ (by decide)]
  by_cases e : i<k
  · simp only [label,w,Nat.div_eq_of_lt e,ite_eq_left e]
    rfl
  have d : i/k=1 := by
    have lo : 1 ≤ i/k := (Nat.le_div_iff_mul_le hk).mpr (by omega)
    have hi2 : i/k < 2 := (Nat.div_lt_iff_lt_mul hk).mpr hi
    omega
  simp only [label,w,d,ite_eq_right e]
  rfl

theorem data {k} (_hk : 0<k) :
    (∀ n, g k n ≤ 4) ∧ (∀ n, g k n=0 ↔ n%13=0 ∨ n%13=1 ∨ n%13=7) := by
  have h : ∀ x : Fin 3, x.val≠0 → ∀ r : Fin 13, V x.val r.val ≤ 4 ∧
      (V x.val r.val=0 ↔ r.val=0 ∨ r.val=1 ∨ r.val=7) := by decide +kernel
  have get (n : Nat) :
      g k n ≤ 4 ∧ (g k n=0 ↔ n%13=0 ∨ n%13=1 ∨ n%13=7) := by
    have u : label w k (n/13)<3 := by unfold label w;grind
    exact h ⟨_,u⟩ (live (n/13/k) (decide (n/13%k=0))) ⟨_,by exact Nat.mod_lt n (by decide : 0<13)⟩
  exact ⟨fun n => (get n).1,fun n => (get n).2⟩

theorem spec {k} (hk : 0<k) : Spec (g k) (26*k) 0 := by
  have pg := pure hk
  apply spec_zero pg
  refine ⟨asTail pg,?_⟩
  rintro d ⟨pos,N,h⟩
  have t := pull (show From (g k) (26*k) 0 from fun n _ => pg.2 n) pg.1
    (show From (g k) d N from h)
  have z := (data hk).2
  have z0 := (z (0+d)).mp ((t 0 (by omega)).trans ((z 0).mpr (by decide)))
  have z1 := (z (1+d)).mp ((t 1 (by omega)).trans ((z 1).mpr (by decide)))
  have a : d=13*(d/13) := by omega
  by_cases ok : 26*k≤d
  · exact ok
  let q := d/13
  let i := k-q
  have c : q>0 ∧ q<2*k := by unfold q;omega
  have b : i<k ∧ k≤i+q ∧ i+q<2*k := by unfold i;omega
  have e := t (13*i+6) (by omega)
  rw [show 13*i+6+d=13*(i+q)+6 by unfold q;omega,mark hk b.2.2,
      mark hk (show i<2*k by omega),ite_eq_right (by omega),ite_eq_left b.1] at e
  omega
end Flip

end Delay
