import Ribbon9
namespace Ninth.Five
open Zones Ninth.Sample PureGame PureGame.Rigidity Delay
noncomputable section
set_option maxHeartbeats 430000
variable {u v c i w : Nat}
def moves (u v : Nat) := [2,3,5,8,10,13*ev u v A-4,13*ev u v B-4,
  13*ev u v R+2,13*ev u v T+2]
def full (u v : Nat) := Delay.eval 13 digit (code u v)
theorem lags (u v : Nat) : ev u v A=u+2*v ∧ ev u v B=u+3*v ∧
    ev u v R=2*u+4*v ∧ ev u v T=2*u+5*v ∧
    ev u v P=10*u+23*v ∧ ev u v finish=12*u+28*v := by
  simp [A,B,R,T,P,finish,ev,cut]

theorem base (u : Nat) (hv : 0<v) :
    let L := moves u v
    let M := 13*ev u v T+2
    L.Nodup ∧ L.length=9 ∧ M∈L ∧ (∀ s ∈ L, 0<s ∧ s≤M) ∧ Pattern 7 (Delay.mem L) := by
  obtain ⟨a,b,r,t,_,_⟩ := lags u v
  refine ⟨?_,rfl,by simp [moves],?_,.inr ⟨rfl,⟨ten,by decide,?_⟩,?_⟩⟩
  · simp [moves];omega
  · intro s sm
    simp [moves] at sm;omega
  · intro s l
    simp [Delay.mem,moves,ten];omega
  intro s sm
  simp [Delay.mem,moves] at sm
  simp;omega

theorem values (u v i c : Nat) (h : c<13) : full u v (13*i+c)=digit (code u v i) c :=
  Delay.index digit _ h

theorem read (d : Cut) (hw : 0<w) (c i u v : Nat) :
    digit (readAt u v i d) c=w ↔ ev u v d≤i ∧ digit (code u v (i-ev u v d)) c=w := by
  unfold readAt
  split
  next h => simp [h]
  next h =>
    have z : digit 0 c=0 := by simp [digit]
    rw [z];omega

theorem backwards (d : Cut) (hi : 0<ev u v d) (hw : 0<w) (hot : Hot 7 c) (hc : c<13) :
    ((c=6 ∨ c=8) ∧ digit (readAt u v i d) (c+4)=w) ↔
      (13*ev u v d-4≤13*i+c ∧ Hot 7 (13*i+c-(13*ev u v d-4)) ∧
        full u v (13*i+c-(13*ev u v d-4))=w) := by
  rw [read _ hw]
  simp [Hot,Seven.Live,Nat.mod_eq_of_lt hc] at hot ⊢
  by_cases h : (c=6 ∨ c=8) ∧ ev u v d≤i
  · rw [show 13*i+c-(13*ev u v d-4)=13*(i-ev u v d)+(c+4) by omega,
      values _ _ _ _ (by omega)]
    omega
  omega

theorem forwards (d : Cut) (hw : 0<w) (hot : Hot 7 c) (hc : c<13) :
    (8≤c ∧ digit (readAt u v i d) (c-2)=w) ↔
      (13*ev u v d+2≤13*i+c ∧ Hot 7 (13*i+c-(13*ev u v d+2)) ∧
        full u v (13*i+c-(13*ev u v d+2))=w) := by
  rw [read _ hw]
  simp [Hot,Seven.Live,Nat.mod_eq_of_lt hc] at hot ⊢
  by_cases h : 8≤c ∧ ev u v d≤i
  · rw [show 13*i+c-(13*ev u v d+2)=13*(i-ev u v d)+(c-2) by omega,
      values _ _ _ _ (by omega)]
    omega
  omega

theorem lookup (hv : 0<v) (hw : 0<w) (hot : Hot 7 c) (hc : c<13) :
    menu (code u v i) (readAt u v i A) (readAt u v i B)
      (readAt u v i R) (readAt u v i T) c w ↔
    ∃ s, Delay.mem (moves u v) s ∧ s≤13*i+c ∧ Hot 7 (13*i+c-s) ∧ full u v (13*i+c-s)=w := by
  obtain ⟨a,b,_,_⟩ := lags u v
  have z := forwards (i:=i) (u:=u) (v:=v) zero hw hot hc
  rw [show readAt u v i zero=code u v i by simp [readAt,ev,zero],
      show 13*ev u v zero+2=2 by simp [ev,zero]] at z
  have w1 := backwards (i:=i) A (by omega : 0<ev u v A) hw hot hc
  have w2 := backwards (i:=i) B (by omega : 0<ev u v B) hw hot hc
  have w3 := forwards (i:=i) (u:=u) (v:=v) R hw hot hc
  have w4 := forwards (i:=i) (u:=u) (v:=v) T hw hot hc
  let K := fun s => s≤13*i+c ∧ Hot 7 (13*i+c-s) ∧ full u v (13*i+c-s)=w
  have no (s) (h : s=3 ∨ s=5 ∨ s=8 ∨ s=10) : ¬K s := by
    simp [K,Hot,Seven.Live,Nat.mod_eq_of_lt hc] at hot ⊢
    omega
  have rest : (∃ s, Delay.mem (moves u v) s ∧ K s) ↔
      K 2 ∨ K (13*ev u v A-4) ∨ K (13*ev u v B-4) ∨ K (13*ev u v R+2) ∨ K (13*ev u v T+2) := by
    simp only [Delay.mem,moves,List.mem_cons,List.not_mem_nil,or_false,or_and_right,exists_or,
      exists_eq_left,no 3 (by decide),no 5 (by decide),no 8 (by decide),no 10 (by decide),false_or]
  refine Iff.trans ?_ rest.symm
  have perm (x y z a b : Prop) : ((x ∨ y) ∨ (z ∨ a ∨ b)) ↔ (z ∨ x ∨ y ∨ a ∨ b) := by
    exact ⟨by grind only,by grind only⟩
  unfold menu
  simp only [and_or_left]
  exact (or_congr (or_congr w1 w2) (or_congr z (or_congr w3 w4))).trans (perm _ _ _ _ _)

theorem firstCells (u : Nat) (hv : 0<v) :
    PrefixCells 7 (Delay.mem (moves u v)) (full u v) (13*ev u v finish) := by
  intro n l h
  let i := n/13
  let c := n%13
  have e : 13*i+c=n := Nat.div_add_mod n 13
  have hc : c<13 := by unfold c;omega
  have hot : Hot 7 c := by unfold c;simpa [Hot] using h
  have b : c∈[6,8,10,12] := by simp [Hot,Seven.Live,Nat.mod_eq_of_lt hc] at hot;simp;omega
  obtain ⟨a,t,z,k⟩ := chart (u:=u) (v:=v) (i:=i) (by omega) c b
  rw [←e]
  unfold Ninth.Cell
  rw [values _ _ _ _ hc]
  refine ⟨a,?_,?_⟩
  · intro s sm le hit val
    exact z ((lookup (u:=u) (i:=i) hv (by omega : 0<digit (code u v i) c) hot hc).mpr ⟨s,sm,le,hit,val⟩)
  intro w hw lt
  change 3≤w at hw
  exact (lookup (i:=i) (u:=u) hv (by omega : 0<w) hot hc).mp (k w (by simp;omega) lt)

end
end Ninth.Five
