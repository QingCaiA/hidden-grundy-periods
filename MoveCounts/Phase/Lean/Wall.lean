import Exclusions
import Growth

namespace Seven
open PureGame PureGame.Rigidity Delay Height13

def Live (r : Nat) := r=6 ∨ r=8 ∨ r=10 ∨ r=12

structure Board (S : Nat → Prop) (g : Nat → Nat) : Prop where
  pos : Positive S
  mex : IsSG S g
  two : S 2
  safe : Avoids S [0,1,6,7,12]
  high : ∀ n, 3 ≤ g n ↔ Live (n%13)
  cycle : ∃ p, Pure g p

theorem makeBoard {S g p A} (hs : Positive S) (sg : IsSG S g)
    (ch : A ∈ choices7) (pr : Prefix S A) (sf : Avoids S [0,1,6,7,12])
    (pu : Pure g p) : Board S g := by
  have b := base7 ch pr sf
  have hw := word_of_prefix hs sg pr (verify7 A ch)
  have tab := palette (by decide) hs sg hw b.1 b.2 (test7 A ch)
  have two := b.1 2 ((show ∀ T ∈ choices7, 2 ∈ T by decide +kernel) A ch)
  refine ⟨hs,sg,two,sf,?_,p,pu⟩
  intro n
  have t := tab n
  by_cases h : Live (n%13)
  · unfold Live at h ⊢
    simp [P7,h] at t
    exact ⟨fun _ => h,fun _ => by omega⟩
  have aux : ∀ r : Fin 13, ¬(r.val=6 ∨ r.val=8 ∨ r.val=10 ∨ r.val=12) →
      get block7 r.val < 3 := by decide +kernel
  have low : get block7 (n%13)<3 := aux ⟨_,by omega⟩ h
  unfold Live at h ⊢
  simp [P7,h] at t
  omega

namespace Board
variable {S : Nat → Prop} {g : Nat → Nat}

theorem reach (B : Board S g) {i r v : Nat} (_hr : r<13) (lo : 3≤v) (lt : v<g (13*i+r)) :
    ∃ j c s, S s ∧ Live c ∧ 13*j+c+s=13*i+r ∧ g (13*j+c)=v := by
  obtain ⟨s,ss,le,e⟩ := (B.mex _).2 _ lt
  let n := 13*i+r-s
  have eq : 13*(n/13)+n%13=n := Nat.div_add_mod n 13
  have h : g n=v := e
  refine ⟨n/13,n%13,s,ss,(B.high n).mp (by omega),?_,by rwa [eq]⟩
  rw [eq]
  exact Nat.sub_add_cancel le

theorem entry (B : Board S g) (i : Nat)
    (off : ∀ s, S s → s%13=9 → 13*i+8<s) :
    g (13*i+6)=3 ∧ g (13*i+8)=4 ∧ g (13*i+10)≠4 := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    have earlier (j) (h : j<i) := ih j h (fun s ss m => by have := off s ss m; omega)
    have a : g (13*i+6)=3 := by
      have hi := (B.high (13*i+6)).mpr (by unfold Live;omega)
      by_cases e : g (13*i+6)=3
      · exact e
      obtain ⟨j,c,s,ss,lc,eq,val⟩ := B.reach (i:=i) (r:=6) (by decide)
        (Nat.le_refl 3) (by omega)
      have pos := B.pos s ss
      have safe := B.safe s ss
      simp only [List.mem_cons,List.not_mem_nil] at safe
      have neg := off s ss
      unfold Live at lc
      have h : c=8 ∧ j<i := by omega
      rw [h.1,(earlier j h.2).2.1] at val
      contradiction
    have b : g (13*i+8)=4 := by
      have hi := (B.high (13*i+8)).mpr (by unfold Live;omega)
      have ne : g (13*i+6) ≠ g (13*i+8) := along B.mex B.two (by omega)
      by_cases e : g (13*i+8)=4
      · exact e
      obtain ⟨j,c,s,ss,lc,eq,val⟩ := B.reach (i:=i) (r:=8) (by decide)
        (show 3≤4 by decide) (by omega)
      have pos := B.pos s ss
      have safe := B.safe s ss
      simp only [List.mem_cons,List.not_mem_nil] at safe
      have neg := off s ss
      unfold Live at lc
      have h : (c=6 ∧ j≤i) ∨ (c=10 ∧ j<i) := by omega
      rcases h with ⟨rfl,h⟩|⟨rfl,h⟩
      · rcases Nat.lt_or_eq_of_le h with h|rfl
        · rw [(earlier j h).1] at val
          contradiction
        omega
      exact False.elim ((earlier j h).2.2 val)
    have ne : g (13*i+8) ≠ g (13*i+10) := along B.mex B.two (by omega)
    exact ⟨a,b,by omega⟩

/-- A row d places before a fresh copy of the initial word.
    No assumption about divisibility of a period is needed. -/
theorem wrap (B : Board S g) (d : Nat) :
    ∃ i, ∀ s r n, S s → r+s=13*d+n → g (13*i+r)≠g n := by
  obtain ⟨p,hp⟩ := B.cycle
  have le := Nat.le_mul_of_pos_left d hp.1
  refine ⟨p*d-d,?_⟩
  intro s r n sm e
  have t := times (show From g p 0 from fun n _ => hp.2 n) (13*d) n (by omega)
  rw [← Nat.mul_assoc,Nat.mul_comm p 13,Nat.mul_assoc] at t
  rw [← t]
  apply along B.mex sm
  omega

theorem needNine (B : Board S g)
    (first : g 10=3) (trigger : ∃ s, S s ∧ (s%13=4 ∨ s%13=9)) :
    ∃ s, S s ∧ s%13=9 := by
  apply Classical.byContradiction
  intro no
  obtain ⟨s,ss,r|r⟩ := trigger
  · obtain ⟨i,h⟩ := B.wrap (s/13)
    have e := B.entry i (fun t st mt => False.elim (no ⟨t,st,mt⟩))
    exact h s 6 10 ss (by omega) (by omega)
  exact no ⟨s,ss,r⟩

/-- Any attempt to exclude both 3 and 4 at D while excluding them at C
    needs two *different* live moves in addition to the short move 2. -/
theorem obstruction (B : Board S g) (i : Nat)
    (thin : ∀ u v, S u → S v → u≠2 → v≠2 →
      (u%13=2 ∨ u%13=4) → (v%13=2 ∨ v%13=4) → u=v)
    (c3 : g (13*i+10)≠3) (c4 : g (13*i+10)≠4)
    (d3 : g (13*i+12)≠3) (d4 : g (13*i+12)≠4) : False := by
  have hi := (B.high (13*i+12)).mpr (by unfold Live;omega)
  have lift (v : Nat) (hv : v=3 ∨ v=4) :
      ∃ s, S s ∧ s≠2 ∧ (s%13=2 ∨ s%13=4) ∧ g (13*i+12-s)=v := by
    obtain ⟨j,c,s,ss,h,e,val⟩ := B.reach (i:=i) (r:=12) (by decide)
      (show 3≤v by omega) (by omega)
    have safe := B.safe s ss
    simp only [List.mem_cons,List.not_mem_nil] at safe
    unfold Live at h
    have eq : g (13*i+12-s)=v := by rwa [show 13*i+12-s=13*j+c by omega]
    refine ⟨s,ss,?_,by omega,eq⟩
    rintro rfl
    rw [show 13*i+12-2=13*i+10 by omega] at eq
    omega
  obtain ⟨u,su,nu,ru,e⟩ := lift 3 (by decide)
  obtain ⟨v,sv,nv,rv,f⟩ := lift 4 (by decide)
  rw [thin _ _ su sv nu nv ru rv] at e
  omega

end Board
end Seven
