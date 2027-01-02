import FourResult
namespace PhaseCount
open PureGame PureGame.Rigidity
set_option maxHeartbeats 3600000
variable {X : List Nat} {g : Nat → Nat} {p M c : Nat}

theorem scarce (short : ∀ i ∈ [2,5,8,11], i ∈ X) (len : X.length ≤ 9) :
    fewLags (fun s => s ∈ X) true ∨ fewLags (fun s => s ∈ X) false := by
  have triple (r : Nat) (h : ¬two (fun s => s∈X) r) :
      ∃ a b c, a∈X ∧ b∈X ∧ c∈X ∧ a%13=r ∧ b%13=r ∧ c%13=r ∧ a≠b ∧ b≠c ∧ a≠c := by
    have fresh (a b : Nat) : ∃ t, t∈X ∧ t%13=r ∧ t≠a ∧ t≠b := by
      apply Classical.byContradiction
      intro bad
      exact h ⟨a,b,fun t m e => by
        by_cases x : t=a
        · exact .inl x
        exact .inr (Classical.byContradiction fun y => bad ⟨t,m,e,x,y⟩)⟩
    obtain ⟨a,u,i,_⟩ := fresh 0 0
    obtain ⟨b,v,j,s,_⟩ := fresh a a
    obtain ⟨c,w,k,t,z⟩ := fresh a b
    exact ⟨a,b,c,u,v,w,i,j,k,Ne.symm s,Ne.symm z,Ne.symm t⟩
  by_cases d : two (fun s => s ∈ X) 6
  · obtain ⟨a,b,h⟩ := d
    left
    refine ⟨a/13,b/13,?_⟩
    intro i hi
    have := h (13*i+6) (by simpa using hi) (by omega)
    omega
  by_cases e : two (fun s => s ∈ X) 7
  · obtain ⟨a,b,h⟩ := e
    right
    refine ⟨a/13+1,b/13+1,?_⟩
    intro i hi
    simp at hi
    have := h (13*i-6) hi.2 (by omega)
    omega
  obtain ⟨a,b,c,u,v,w,i,j,k,r,s,t⟩ := triple 6 d
  obtain ⟨x,y,z,hx,hy,hz,ix,jy,kz,rx,sy,tz⟩ := triple 7 e
  have nd : [2,5,8,11,a,b,c,x,y,z].Nodup := by
    simp [List.nodup_cons]
    repeat' first | constructor | omega
  have sub : [2,5,8,11,a,b,c,x,y,z] ⊆ X := by
    intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      first | assumption | exact short _ (by decide)
  have n : 10 ≤ X.length := nd.length_le_of_subset sub
  omega

theorem smallExponent (sg : IsSG (fun s => s ∈ X) g)
    (pos : ∀ s ∈ X, 0<s ∧ s≤M) (len : X.length ≤ 9)
    (hp : Pure (fun n => g n=0) 13) (l : Least g p)
    (large : 6852≤M) (exp : 2^M ≤ p^c) (small : c≤5) :
    Losses g 7 ∨ (Losses g 4 ∧ c=5 ∧
      fewLags (fun s => s ∈ X) false ∧ ¬fewLags (fun s => s ∈ X) true) := by
  have hs : Positive (fun s => s ∈ X) := fun _ m => (pos _ m).1
  have no : ¬ Pure g 13 := by
    intro pure
    have b := l.2 13 ⟨pure.1,0,fun n _ => pure.2 n⟩
    have e := Nat.le_trans exp (Nat.le_trans (Nat.pow_le_pow_left b c)
      (Nat.pow_le_pow_right (by decide) small))
    have lo := Nat.pow_le_pow_right (n:=2) (i:=20) (j:=M) (by decide) (by omega)
    exact Nat.not_lt_of_ge (Nat.le_trans lo e) (by decide)
  rcases (boundary13_iff hs sg hp).mp no with ⟨seven,_⟩|⟨four,_,pr⟩
  · exact .inl seven
  have short (i) (a : i ∈ [2,5,8,11]) : i ∈ X := by
    simp at a
    exact (pr _ (by omega)).mpr (by simp [choice4];omega)
  have absent : ¬fewLags (fun s => s ∈ X) true := by
    intro h
    have t : 6≤c := fourExponent sg pos four h l large exp
    omega
  have b := (scarce short len).resolve_left absent
  have t : 5≤c := fourExponent sg pos four b l large exp
  exact .inr ⟨four,by omega,b,absent⟩

end PhaseCount
