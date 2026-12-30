import Cross
import SeedLift

namespace Oct
open PureGame PureGame.Rigidity Delay Height13 Seven

theorem earlyLeft {S g a b} (B : Board S g) (ha : Nine S a)
    (sb : S (13*b-2)) (hb : 0<b) (le : b≤a)
    (no4 : ∀ s, S s → s%13≠4) : False := by
  have h (i) : g (13*i+8)≠3 ∧ g (13*i+10)=3 ∧ g (13*i+12)≠3 := by
    induction i using Nat.strongRecOn with
    | ind i ih =>
      have y : g (13*i+8)≠3 := by
        by_cases k : i<b
        · have := (before B ha (i:=i) (by omega)).2.1
          omega
        have t : g (13*(i-b)+10)≠g (13*i+8) := along B.mex sb (by omega)
        rw [(ih _ (by omega)).2.1] at t
        exact Ne.symm t
      have z : g (13*i+10)=3 := by
        by_cases k : g (13*i+10)=3
        · exact k
        have := (B.high (13*i+10)).mpr (by unfold Live;omega)
        obtain ⟨j,c,s,ss,hc,e,v⟩ := B.reach (i:=i) (r:=10) (by decide)
          (Nat.le_refl 3) (by omega)
        have safe := B.safe s ss
        simp only [List.mem_cons,List.not_mem_nil] at safe
        have := no4 s ss
        have := B.pos s ss
        unfold Live at hc
        have opt : (c=8 ∧ j≤i) ∨ (c=12 ∧ j<i) := by omega
        rcases opt with ⟨rfl,l⟩|⟨rfl,l⟩
        · rcases Nat.lt_or_eq_of_le l with d|rfl
          · exact False.elim ((ih _ d).1 v)
          omega
        exact False.elim ((ih _ l).2.2 v)
      have w : g (13*i+10)≠g (13*i+12) := along B.mex B.two (by omega)
      exact ⟨y,z,by omega⟩
  obtain ⟨i,w⟩ := B.wrap a
  have := ha.1
  have e := (before B ha (i:=0) (by omega)).1
  exact w _ 10 (13*0+6) ha.2.1 (by omega) ((h i).2.1.trans e.symm)

def Wing (s : Nat) := s≠2 ∧ (s%13=2 ∨ s%13=4)
def Back (a s : Nat) := s≠13*a-4 ∧ (s%13=9 ∨ s%13=11)
def Pieces (S : Nat → Prop) (F : List Nat) (a u v : Nat) :=
  ∀ s, S s ↔ s∈F ∨ s=13*a-4 ∨ s=u ∨ s=v

theorem fill {L F : List Nat} {a u v} (ha : Nine (Delay.mem L) a)
    (size : L.length≤8) (sub : ∀ x ∈ F, Delay.mem L x)
    (which : F=ten ∨ F=eleven) (su : Delay.mem L u) (sv : Delay.mem L v)
    (nu : u∉F) (nv : v∉F) (du : u≠13*a-4) (dv : v≠13*a-4) (ne : u≠v) :
    Pieces (Delay.mem L) F a u v := by
  have pos := ha.1
  have nd : (u::v::(13*a-4)::F).Nodup := by
    simp only [List.nodup_cons,List.mem_cons]
    refine ⟨fun h => h.elim ne (fun i => i.elim du nu),fun i => i.elim dv nv,?_,?_⟩
    · rcases which with rfl|rfl <;> simp [ten,eleven] <;> omega
    rcases which with rfl|rfl <;> decide
  have inc : u::v::(13*a-4)::F ⊆ L := by
    intro i h
    simp only [List.mem_cons] at h
    rcases h with rfl|rfl|rfl|h
    · exact su
    · exact sv
    · exact ha.2.1
    exact sub _ h
  intro s
  constructor
  · intro ss
    by_cases h : s∈u::v::(13*a-4)::F
    · simp only [List.mem_cons] at h
      exact h.elim (fun e => .inr (.inr (.inl e))) fun j =>
        j.elim (fun e => .inr (.inr (.inr e))) fun k => k.elim (fun e => .inr (.inl e)) Or.inl
    have more := List.nodup_cons.mpr (And.intro h nd)
    have ii : s::u::v::(13*a-4)::F ⊆ L := by
      intro i m
      rcases List.mem_cons.mp m with rfl|k
      · exact ss
      exact inc k
    have c := more.length_le_of_subset ii
    have len : F.length=5 := by rcases which with rfl|rfl <;> rfl
    simp only [List.length_cons,len] at c
    omega
  rintro (m|rfl|rfl|rfl)
  · exact sub _ m
  · exact ha.2.1
  · exact su
  exact sv

def Shapes (S : Nat → Prop) :=
  ∃ a u v, Nine S a ∧ Wing u ∧ u≠v ∧
    ((Pieces S ten a u v ∧ Back a v ∧ ¬S 11 ∧
      (v%13=11 → 13*a-2<v)) ∨
     (Pieces S eleven a u v ∧ Wing v ∧ u%13=4 ∧ ¬S 10))

theorem short {L : List Nat} {g a} (B : Board (Delay.mem L) g) (ha : Nine (Delay.mem L) a)
    (size : L.length≤8) (sub : ∀ x ∈ eleven, Delay.mem L x)
    (h8 : g 8=4) (h10 : g 10=3) : Shapes (Delay.mem L) := by
  have pos := ha.1
  have st := sub 11 (by decide)
  have nt : ¬Thin (Delay.mem L) := fun thin =>
    forbidLeft B ha thin (b:=1) (d:=1) (j:=0) st (by decide) (by decide) pos rfl h8 h10
  have ex : ∃ u, Delay.mem L u ∧ u%13=4 := by
    apply Classical.byContradiction
    intro no
    exact earlyLeft B ha (b:=1) st (by decide) pos (fun s ss m => no ⟨s,ss,m⟩)
  obtain ⟨u,su,mu⟩ := ex
  have ex' : ∃ v, Delay.mem L v ∧ Wing v ∧ u≠v := by
    apply Classical.byContradiction
    intro no
    apply nt
    intro x y sx sy nx ny rx ry
    have i : ¬u≠x := fun h => no ⟨x,sx,⟨nx,rx⟩,h⟩
    have j : ¬u≠y := fun h => no ⟨y,sy,⟨ny,ry⟩,h⟩
    omega
  obtain ⟨v,sv,wv,ne⟩ := ex'
  unfold Wing at wv
  have ps := fill ha size sub (.inr rfl) su sv (by simp [eleven];omega)
    (by simp [eleven];omega) (by omega) (by omega) ne
  refine ⟨a,u,v,ha,by unfold Wing;omega,ne,.inr ⟨ps,wv,mu,?_⟩⟩
  intro t
  have := (ps 10).mp t
  simp [eleven] at this
  omega

end Oct
