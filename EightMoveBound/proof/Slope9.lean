import FamilyStep9
import Finite9

namespace Ninth.Five
open Zones Ninth.Sample PureGame PureGame.Rigidity Delay
noncomputable section
set_option maxHeartbeats 2500000
variable {u v i d : Nat} {g : Nat → Nat}

theorem marker (hi : i<ev u v P) :
    digit (code u v i) 8=5 ↔ ev u v (cut 10 2)≤i := by
  have b : i<ev u v finish := by simp [ev,finish,P,cut] at *;omega
  obtain ⟨j,h,z⟩ := sample order u v i b (by decide)
  have e : code u v i=code 1 1 j := by
    simpa [code,ev,zero,atRef] using
      (scanEq (s:=tape) (d:=zero) (u:=u) (v:=v) (i:=i) (j:=j)
        (fun a m => z a (List.mem_append_left _ m)) (by simp [ev,zero]))
  have w := z P (List.mem_append_left _ (List.mem_cons_of_mem _ (by
    apply List.mem_map.mpr
    exact ⟨(P,9),by simp [tape],rfl⟩)))
  have l : j<33 := w.mp hi
  have m := z (cut 10 2) (List.mem_append_left _ (List.mem_cons_of_mem _ (by
    apply List.mem_map.mpr
    exact ⟨(cut 10 2,2),by simp [tape],rfl⟩)))
  change _ ↔ j<32 at m
  have test : ∀ r : Fin 33, digit (code 1 1 r.val) 8=5 ↔ 32≤r.val := by decide +kernel
  rw [e,test ⟨j,l⟩]
  change 32≤j ↔ _
  omega

theorem certified (hv : 0<v) (D : Model 7 (Delay.mem (moves u v)) g) :
    Pure g (13*ev u v P) ∧ Spec g (13*ev u v P) 0 := by
  obtain ⟨a,b,r,t,p,e⟩ := lags u v
  have endcut : ev u v (cut 10 2)=10*u+22*v := by simp [ev,cut]
  have atLive (i c) (hi : i<ev u v finish) (hc : c<13) (z : Hot 7 c) :
      g (13*i+c)=digit (code u v i) c := by
    have x := D.recover (firstCells u hv) (13*i+c) (by omega) (by simpa [Hot] using z)
    exact x.symm.trans (values _ _ _ _ hc)
  have bd : ∀ s, Delay.mem (moves u v) s → s≤13*ev u v T+2 :=
    fun s h => ((base u hv).2.2.2.1 s h).2
  have w : SGCert.Window g (13*ev u v T+2) 0 (13*ev u v P) := by
    intro n _ l
    by_cases h : Hot 7 n
    · let i := n/13
      let c := n%13
      have hc : c<13 := by unfold c;omega
      have z : Hot 7 c := by unfold c;simpa [Hot] using h
      have hn : 13*i+c=n := Nat.div_add_mod n 13
      have hi : i<ev u v T := by
        simp [Hot,Seven.Live,Nat.mod_eq_of_lt hc] at z;omega
      rw [show n+13*ev u v P=13*(i+ev u v P)+c by omega,atLive _ c (by omega) hc z,
        repeatCode hi,←hn,atLive _ c (by omega) hc z]
    have u' : ¬Hot 7 (n+13*ev u v P) := fun x => h ((hotAdd _ _ (by omega : (13*ev u v P)%13=0)).mp x)
    rw [D.frozen _ u',D.frozen _ h]
    simp [low,Nat.add_mul_mod_self_left]
  have pp : 0<13*ev u v P := by omega
  have pure : Pure g (13*ev u v P) :=
    ⟨pp,fun i => (SGCert.window D.pos D.sg bd).mp w i (by omega)⟩
  refine ⟨pure,(SGCert.certify D.pos D.sg bd pp pp w w ?_ (by omega)).1⟩
  intro q hq dv lt y
  have pu : Pure g q := ⟨hq,fun i => (SGCert.window D.pos D.sg bd).mp y i (by omega)⟩
  have m := D.modulus pu
  have half : 2*q≤13*ev u v P := by
    obtain ⟨d,eq⟩ := dv
    have dd : 2≤d := by
      by_cases h : d≤1
      · have := Nat.mul_le_mul_left q h;rw [Nat.mul_one] at this;omega
      omega
    rw [eq,Nat.mul_comm 2]
    exact Nat.mul_le_mul_left q dd
  let z := ev u v (cut 10 2)
  have hot : Hot 7 8 := by unfold Hot Seven.Live;decide
  have lz : z<ev u v P := by unfold z;omega
  have hle : q/13≤z := by unfold z;omega
  have eq := pu.2 (13*(z-q/13)+8)
  rw [show 13*(z-q/13)+8+q=13*z+8 by omega,
    atLive _ _ (by omega) (by decide) hot,atLive _ _ (by omega) (by decide) hot] at eq
  have u' := (marker lz).mpr (Nat.le_refl z)
  have v' := (marker (u:=u) (v:=v) (i:=z-q/13) (by omega)).mp (eq.symm.trans u')
  change z ≤ z-q/13 at v'
  omega

theorem family {n k : Nat} (hk : 0<k) (hn : 2*k≤n) :
    let S := [2,3,5,8,10,13*n-4,13*(n+k)-4,13*(2*n)+2,13*(2*n+k)+2]
    let M := 13*(2*n+k)+2
    let p := 13*(10*n+3*k)
    S.Nodup ∧ S.length=9 ∧ M∈S ∧ (∀ s∈S, 0<s ∧ s≤M) ∧
    4*M<p ∧ p+26*k+10=5*M ∧
    ∃ g, IsSG (Delay.mem S) g ∧ Losses g 7 ∧ Pure (fun i => g i=0) 13 ∧
      Least (fun i => g i=0) 13 ∧ Pure g p ∧ Spec g p 0 := by
  let u := n-2*k
  obtain ⟨nd,len,m,bd,pat⟩ := base u hk
  have pos : Positive (Delay.mem (moves u k)) := fun s h => (bd s h).1
  obtain ⟨g,sg⟩ := Aligned8.sg_exists pos
  have model := project pat pos sg
  have good := certified hk model
  have claim := And.intro (And.intro nd (And.intro len (And.intro m bd)))
    (And.intro sg (And.intro model.loss (And.intro model.word good)))
  obtain ⟨a,b,r,t,p,_⟩ := lags u k
  unfold u at *
  unfold moves at claim
  rw [show ev (n-2*k) k A=n by omega,show ev (n-2*k) k B=n+k by omega,
      show ev (n-2*k) k R=2*n by omega,show ev (n-2*k) k T=2*n+k by omega,
      show ev (n-2*k) k P=10*n+3*k by omega] at claim
  exact ⟨claim.1.1,claim.1.2.1,claim.1.2.2.1,claim.1.2.2.2,by omega,by omega,
    g,claim.2.1,claim.2.2.1,claim.2.2.2.1.1,claim.2.2.2.1.2,claim.2.2.2.2⟩

end
end Ninth.Five
