import FirstMask
namespace FirstMask
open PureGame Delay Seven ZSix Residual
set_option maxHeartbeats 3000000
variable {S : Nat → Prop} {g : Nat → Nat} {a r b i j d : Nat}
variable (D : Row S g a r b)
include D

theorem locate (ar : a<r) (ne : b%(2*(a+r))≠a) : b%(2*(a+r))=a+r := by
  obtain ⟨d,pd,da,ph,edge⟩ := existsD D ar
  have pa := D.ha.1;have ab := D.hb
  let T := 2*(a+r)
  let k := (b-a)%T
  have kl : k<T := Nat.mod_lt _ (by unfold T;omega)
  have kb : k≤b-a := Nat.mod_le _ _
  have rem (j : Nat) (lo : b≤j+k+a) (up : j+k+a<b+T) :
      j%(2*(a+r))=j+k+a-b := by
    have h := Nat.mod_add_div (b-a) T
    change k+T*((b-a)/T)=b-a at h
    change j%T=_
    conv => lhs;rw [show j=(j+k+a-b)+T*((b-a)/T) by omega]
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega : j+k+a-b<T)]
  have no (j : Nat) (l : k≤j) (u : j<k+a) (lt : j<T) :
      ∃ t, t<b ∧ t%(2*(a+r))=j ∧ ¬y g t := by
    let i := b-a+(j-k)
    have hi : i<b := by unfold i;omega
    exact ⟨i,hi,(rem i (by unfold i;omega) (by unfold i;omega)).trans (by unfold i;omega),
      free D hi (by unfold i;omega)⟩
  have nz : k≠0 := by
    intro e
    have m := rem b (by omega) (by unfold T at *;omega)
    exact ne (by omega)
  by_cases h : k<a+r
  · have le : k≤r := by
      by_cases s : k≤r
      · exact s
      obtain ⟨t,ht,mt,v⟩ := no (a+r) (by omega) (by omega) (by unfold T;omega)
      exact False.elim (v ((other D (j:=0) ht (by omega) (by omega)).mpr (start pa)))
    by_cases eq : k=r
    · have m := rem b (by omega) (by unfold T at *;omega)
      omega
    have ak : a<k := by
      by_cases s : a<k
      · exact s
      obtain ⟨t,ht,mt,v⟩ := no a (by omega) (by omega) (by unfold T;omega)
      have q := swap pa 0
      rw [Nat.zero_add,start pa] at q
      exact False.elim (v ((half D ht (by omega : a<a+r) mt).mpr ⟨ar,by omega⟩))
    have run (j : Nat) (l : k≤j) (u : j<k+a) (lt : j<r) : phase a j=3 := by
      obtain ⟨i,hi,m,v⟩ := no j l u (by unfold T;omega)
      exact (bits a j).resolve_right (fun t => v ((half D hi (by omega) m).mpr ⟨lt,t⟩))
    have w := gap pd da ar (by omega : d≤k) (by omega : k<r) (h:=3)
      (fun l => by have := edge l;omega) run
    have dg : a+d≤r := by
      by_cases s : a+d≤r
      · exact s
      have e := run k (by omega) (by omega) (by omega)
      have q := swap pa (k-a)
      rw [show k-a+a=k by omega,start (by omega : k-a<a)] at q;omega
    have u := half D (i:=b-a-d) (j:=k-d) (by omega) (by omega)
      ((rem _ (by omega) (by unfold T at *;omega)).trans (by omega))
    exact False.elim (prior D ar pd da ph (by omega) (.inl dg)
      (u.mpr ⟨by omega,(bits a _).resolve_left w⟩))
  let v := k-(a+r)
  have kv : k=v+(a+r) := by unfold v;omega
  have vl : v<a+r := by unfold T at *;omega
  have run (j : Nat) (l : v≤j) (u : j<v+a) (lt : j<a+r) : phase a j=4 := by
    obtain ⟨i,hi,m,t⟩ := no (j+(a+r)) (by omega) (by omega) (by unfold T;omega)
    exact (bits a j).resolve_left (fun e => t ((other D hi lt m).mpr e))
  have av : a≤v := by
    by_cases s : v<a
    · have := run v (by omega) (by omega) vl;have := start s;omega
    omega
  have w := gap pd da (by omega : a<a+r) (by omega : d≤v) vl (h:=4) (by
    intro l
    have f := swap pa (r-d-1)
    rw [show r-d-1+a=a+r-d-1 by omega,edge l] at f
    omega) run
  have u := other D (i:=b-a-d) (j:=v-d) (by omega) (by omega)
    ((rem _ (by omega) (by unfold T at *;omega)).trans (by omega))
  exact False.elim (prior D ar pd da ph (by omega) (.inr (by omega))
    (u.mpr ((bits a _).resolve_right w)))
end FirstMask
