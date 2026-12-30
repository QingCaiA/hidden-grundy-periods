import Joint
import TraceTwo
import FirstStop
import PeriodCert
namespace Residual
open PureGame PureGame.Rigidity Delay Seven Oct ZSix
set_option maxHeartbeats 3000000
variable {S : Nat → Prop} {g : Nat → Nat} {a r b v p M : Nat}

theorem noTwo (h : TwoLeft S g) : False := by
  obtain ⟨a,r,b,D,k,m,⟨d,l,u,e⟩,_,_⟩ := h
  exact Narrow.impossible (S:=S) (g:=g) (a:=a) (r:=r) (b:=b) (d:=d) ⟨D,k,l,u,e,m⟩

theorem secondPeriod (D : Plan S g a r b) : Pure g (13*(b+r)) := by
  by_cases u : r≤a
  · exact secondAll D u
  by_cases t : Band g a b
  · exact second D t
  obtain ⟨d,lo,_,mod⟩ := D.tail rfl t
  by_cases w : d=0
  · rw [w,Nat.add_zero] at mod
    have v := D.hb
    have k : 2*(a+r)≤b := by
      by_cases h : b<2*(a+r)
      · rw [Nat.mod_eq_of_lt h] at mod;omega
      omega
    exact False.elim (D.inert k (.inl ⟨rfl,mod⟩))
  exact False.elim (noTwo ⟨a,r,b,D,by omega,t,⟨d,by omega,lo,mod⟩,
    fun _ h k => D.endX rfl h k,fun _ h k => D.guard h k⟩)

/-- A pure shift cannot bury the first high occurrence of Z. -/
theorem lower (D : PlusTwo S g a r b v) (pu : Pure g p) :
    13*b<p ∧ 13*r<p := by
  have marker (c) (hc : Live (c%13)) : Live ((c+p)%13) := by
    apply (D.high _).mp
    rw [pu.2]
    exact (D.high _).mpr hc
  have s := marker 6 (by unfold Live;decide)
  have t := marker 8 (by unfold Live;decide)
  have u := marker 10 (by unfold Live;decide)
  have k := marker 12 (by unfold Live;decide)
  have mod : p%13=0 := by unfold Live at *;omega
  obtain ⟨i,h⟩ := D.mustBreak
  let n := (13*i+10)%p
  have n0 : n<p := Nat.mod_lt _ pu.1
  have e : n%13=10 := by
    have q := Nat.mod_mod_of_dvd (13*i+10) (Nat.dvd_of_mod_eq_zero mod)
    unfold n
    omega
  have val : 4<ZSix.Z g (n/13) := by
    unfold ZSix.Z at *
    rw [show 13*(n/13)+10=n by omega]
    unfold n
    rwa [pure_mod pu]
  have k1 : b≤n/13 := Nat.le_of_not_gt (fun f => by have := D.zcap f;omega)
  have k2 : r≤n/13 := Nat.le_of_not_gt (fun f => by
    have := D.earlyWord f
    have := bits a (n/13)
    omega)
  omega

theorem secondExact (D : Plan S g a r b) : Spec g (13*(b+r)) 0 := by
  have q := secondPeriod D
  apply spec_zero q
  refine ⟨asTail q,?_⟩
  rintro t ⟨pt,N,rep⟩
  have e := pull (show From g (13*(b+r)) 0 from fun i _ => q.2 i) q.1
    (show From g t N from rep)
  have u : Pure g t := ⟨pt,fun i => e _ (by omega)⟩
  by_cases l : 13*(b+r)≤t
  · exact l
  have h : Pure g (13*(b+r)-t) := by
    refine ⟨by omega,fun i => ?_⟩
    rw [←u.2 (i+(13*(b+r)-t)),show i+(13*(b+r)-t)+t=i+13*(b+r) by omega,q.2]
  have := lower D u;have := lower D h;omega

/-- A decision criterion before assuming purity. M can be any certified bound. -/
theorem test (pa : 0<a) (pr : 0<r) (ab : a<b) (ps : Pieces S ten a (13*r+2) (13*b-2))
    (lead : Lead a (13*r+2) (13*b-2)) (sg : IsSG S g) (bd : ∀ s, S s → s≤M) :
    ((∃ q, Pure g q) ↔ T1Cert.Window g M 0 (13*(b+r))) ∧
    ((∃ q, Pure g q) → Spec g (13*(b+r)) 0 ∧
      (∀ t N, (0<t ∧ From g t N) ↔ 0<t ∧ 13*(b+r) ∣ t) ∧ 13*(b+r)≤2*M) := by
  have pos : Positive S := by
    intro t m;have := (ps t).mp m;simp [ten] at this;omega
  have red (h : ∃ q, Pure g q) : Plan S g a r b := by
    obtain ⟨q,pu⟩ := h
    have sf : Avoids S [0,1,6,7,12] := by
      intro t m;have := (ps t).mp m;simp [ten] at this;simp;omega
    have pre : ∃ A ∈ choices7, Prefix S A := by
      by_cases w : a=1
      · refine ⟨[10,9,8,5,3,2],by decide,fun t ht => ?_⟩
        rw [ps];simp [ten];omega
      refine ⟨[10,8,5,3,2],by decide,fun t ht => ?_⟩
      rw [ps];simp [ten];omega
    obtain ⟨A,m,hp⟩ := pre
    refine ⟨fieldOf pos sg m hp sf pu,⟨pa,(ps _).mpr (.inr (.inl rfl)),?_⟩,pr,ab,ps,.inr rfl,lead⟩
    intro t h e;have := (ps t).mp h;simp [ten] at this;omega
  refine ⟨⟨fun h => (T1Cert.window pos sg bd).mpr (secondExact (red h)).2.1,
    fun w => ⟨13*(b+r),by omega,fun i => (T1Cert.window pos sg bd).mp w i (by omega)⟩⟩,?_⟩
  intro h
  have D := red h
  have e := secondExact D
  refine ⟨e,fun t N => ?_,?_⟩
  · simpa using exact_shifts e t N
  have := bd _ D.su;have := bd _ D.sv;omega

theorem main (W : Nat → Prop) (c : Nat) :
    Delay.Hides W 8 c ↔
    W=PureExp.profile ∧ 0<c ∧ Pure W 13 ∧ Least W 13 ∧
      (Trials W c OneLeft ∨ Trials W c FiveLeft) := by
  rw [ZSix.main]
  have t : ¬Trials W c TwoLeft := by
    intro h
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,z⟩ := h 0
    exact noTwo z
  simp [t]
theorem onlyFive (W : Nat → Prop) (c : Nat) :
    Delay.Hides W 8 c ↔
    W=PureExp.profile ∧ 0<c ∧ Pure W 13 ∧ Least W 13 ∧ Trials W c FiveLeft := by
  rw [main]
  have t : ¬Trials W c OneLeft := by
    intro h
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,z⟩ := h 0
    exact FirstMask.noOne z
  simp [t]
end Residual
