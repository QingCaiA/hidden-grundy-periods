import Rank
import Four

/-! Two 13-column applications. The finite test uses the truncated
    palette principle from Delay.palette, including an initial row. -/
namespace Rank
open R16
set_option synthInstance.maxSize 8192
set_option maxRecDepth 70000
set_option maxHeartbeats 16000000

abbrev Mask := Nat → List Nat
def Test (F A D : List Nat) (P₀ P : Mask) :=
  (∀ i : Fin 13, ∀ x ∈ P₀ i.val, x ∈ P i.val) ∧
  (∀ s ∈ F, s<13) ∧
  ∀ i : Fin 13, ∀ v : Fin 5,
    (v.val ∉ P₀ i.val →
      (v.val<4 ∧ ∃ s ∈ F, s≤i.val ∧ P₀ (i.val-s)=[v.val]) ∨
      (∃ u : Fin 4, u.val<v.val ∧ ∀ s ∈ A, s≤i.val → u.val ∉ P₀ (i.val-s))) ∧
    (v.val ∉ P i.val →
      (v.val<4 ∧ ∃ s ∈ F, P ((i.val+13-s)%13)=[v.val]) ∨
      (∃ u : Fin 4, u.val<v.val ∧ ∀ s ∈ D, u.val ∉ P ((i.val+13-s)%13)))
theorem mask {F A D : List Nat} {P₀ P : Mask} {S : Rule} {g : Nat → Nat}
    (hs : Pos S) (sg : SG S g) (base : ∀ s ∈ F, S s)
    (small : ∀ s, S s → s<13 → s ∈ A) (safe : ∀ s, S s → s%13 ∈ D)
    (test : Test F A D P₀ P) (i : Nat) : min (g i) 4 ∈ P (i%13) := by
  have init (n : Nat) (hn : n<13) : min (g n) 4 ∈ P₀ n := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      apply Classical.byContradiction
      intro bad
      rcases (test.2.2 ⟨n,hn⟩ ⟨min (g n) 4,by omega⟩).1 bad with
        ⟨lo,s,m,h,eq⟩ | ⟨u,lt,miss⟩
      · change min (g n) 4<4 at lo
        change s≤n at h
        change P₀ (n-s)=[min (g n) 4] at eq
        have sm := base s m
        have := hs s sm
        have a := ih (n-s) (by omega) (by omega)
        rw [eq,List.mem_singleton] at a
        exact (sg n).1 ⟨s,n-s,sm,by omega,by omega⟩
      · change u.val < min (g n) 4 at lt
        obtain ⟨s,j,sm,e,v⟩ := (sg n).2 u.val (by omega)
        have := hs s sm
        have a := ih j (by omega) (by omega)
        rw [v,Nat.min_eq_left (by omega : u.val≤4)] at a
        apply miss s (small s sm (by omega)) (by change s≤n; omega)
        change u.val ∈ P₀ (n-s)
        rwa [show n-s=j by omega]
  induction i using Nat.strongRecOn with
  | ind n ih =>
    by_cases first : n<13
    · rw [Nat.mod_eq_of_lt first]
      exact test.1 ⟨_,first⟩ _ (init _ first)
    apply Classical.byContradiction
    intro bad
    rcases (test.2.2 ⟨n%13,by omega⟩ ⟨min (g n) 4,by omega⟩).2 bad with
      ⟨lo,s,m,eq⟩ | ⟨u,lt,miss⟩
    · change min (g n) 4<4 at lo
      change P ((n%13+13-s)%13)=[min (g n) 4] at eq
      have sm := base s m
      have := hs s sm
      have := test.2.1 s m
      have a := ih (n-s) (by omega)
      rw [show (n-s)%13=(n%13+13-s)%13 by omega,eq,List.mem_singleton] at a
      exact (sg n).1 ⟨s,n-s,sm,by omega,by omega⟩
    · change u.val < min (g n) 4 at lt
      obtain ⟨s,j,sm,e,v⟩ := (sg n).2 u.val (by omega)
      have := hs s sm
      have a := ih j (by omega)
      rw [v,Nat.min_eq_left (by omega : u.val≤4),
        show j%13=(n%13+13-s%13)%13 by omega] at a
      exact miss _ (safe s sm) a

def F4 := [2,5,6,8,11]
def D4 := [2,5,6,7,8,11]
def D7 := [2,3,4,5,8,9,10,11]
def cell4 (i : Nat) := [0,0,1,1,0,2,1,3,2,2,3,3,2][i]?.getD 0
def cell7 (i : Nat) := [0,0,1,1,2,2,3,0,4,1,3,2,4][i]?.getD 0
def act4 (i : Nat) : Bool := i==5 || i==12
def act7 (i : Nat) : Bool := i==6 || i==8 || i==10 || i==12
def P4 (i : Nat) : List Nat := if act4 i then [2,4] else [cell4 i]
def P7 (i : Nat) : List Nat := if act7 i then [3,4] else [cell7 i]

def covered (S : Rule) (q : Nat) (C : List Nat) :=
  ∀ s, S s → s%13 ∈ C → mirror S q s
def finiteSide (S : Rule) (q M : Nat) (C : List Nat) :=
  ∀ s, S s → s%13 ∈ C → s≤M ∨ mirror S q s

def phase (act : Nat → Bool) (rev : Bool) (i : Nat) :=
  if act i then if rev then 13-i else i else 0

def OrderTest (act : Nat → Bool) (D fw bw : List Nat) (rev : Bool) :=
  ∀ x : Fin 13, ∀ r ∈ D, 
    phase act rev ((x.val+r)%13) ≠ 0 → act x.val=true →
      r ∈ bw ∨ (r ∈ fw ∧ phase act rev x.val < phase act rev ((x.val+r)%13))
theorem by_columns {S : Rule} {g : Nat → Nat} {q M : Nat}
    {D fw bw : List Nat} {act : Nat → Bool} {rev : Bool}
    (sg : SG S g) (hq : 0<q) (mod : q%13=0) (safe : ∀ s, S s → s%13 ∈ D)
    (static : ∀ n, phase act rev (n%13)=0 → g (n+q)=g n)
    (off : ∀ j s, S s → act (j%13)=false → phase act rev ((j+s)%13)≠0 →
        (s≤M ∧ phase act rev (j%13) < phase act rev ((j+s)%13)) ∨
        mirror S q s ∨ (∀ y, y+q=j+s → g j≠g y))
    (check : OrderTest act D fw bw rev)
    (a : covered S q bw) (b : finiteSide S q M fw) : Tail g q := by
  apply stabilize (M:=M) (A:=0) (R:=fun n => phase act rev (n%13)) sg hq
  · intro i; rw [show (i+q)%13=i%13 by omega]
  · exact fun n _ => static n
  intro j s hs nz
  cases hv : act (j%13) with
  | false => exact off j s hs hv nz
  | true =>
    have h := check ⟨j%13,by omega⟩ (s%13) (safe s hs)
    dsimp only at h
    rw [show (j%13+s%13)%13=(j+s)%13 by omega] at h
    rcases h nz hv with p | ⟨p,r⟩
    · exact .inr (.inl (a s hs p))
    rcases b s hs p with sm|mi
    · exact .inl ⟨sm,r⟩
    · exact .inr (.inl mi)

theorem seven {S : Rule} {g : Nat → Nat} {q M : Nat}
    (hs : Pos S) (sg : SG S g) (base : ∀ s ∈ [2,3,5,8], S s) (ten : S 10 ∨ S 11)
    (safe : ∀ s, S s → s%13 ∈ D7) (hq : 0<q) (mod : q%13=0)
    (side : (covered S q [9,11] ∧ finiteSide S q M [2,4]) ∨
            (covered S q [2,4] ∧ finiteSide S q M [9,11])) :
    (∀ n, g n=0 ↔ PureExp.profile n) ∧ Tail g q := by
  have sm (s) (h : S s) (l : s<13) : s ∈ D7 := by
    simpa [Nat.mod_eq_of_lt l] using safe s h
  have tab : ∀ n, min (g n) 4 ∈ P7 (n%13) := by
    rcases ten with t|t
    · exact mask hs sg (P₀:=P7) (F:=10::[2,3,5,8]) (by simpa using And.intro t base)
        sm safe (by unfold Test;decide +kernel)
    · exact mask hs sg (P₀:=P7) (F:=11::[2,3,5,8]) (by simpa using And.intro t base)
        sm safe (by unfold Test;decide +kernel)
  have shape (n : Nat) :
      (g n=0 ↔ PureExp.profile n) ∧ (act7 (n%13)=true ↔ 3≤g n) ∧
      (act7 (n%13)=false → g n=cell7 (n%13)) := by
    have cert : ∀ j : Fin 13, ∀ v : Fin 5, v.val ∈ P7 j.val →
        (v.val=0 ↔ PureExp.profile j.val) ∧ (act7 j.val=true ↔ 3≤v.val) ∧
        (act7 j.val=false → v.val=cell7 j.val ∧ v.val<4) := by decide +kernel
    have h := cert ⟨n%13,by omega⟩ ⟨_,by omega⟩ (tab n)
    simp only [PureExp.profile,Nat.mod_mod] at h ⊢
    refine ⟨?_,?_,?_⟩
    · omega
    · exact h.2.1.trans (by omega)
    · intro t;have := h.2.2 t;omega
  refine ⟨fun n => (shape n).1,?_⟩
  have static (rev : Bool) (n) (z : phase act7 rev (n%13)=0) : g (n+q)=g n := by
    have test : ∀ b : Bool, ∀ j : Fin 13, phase act7 b j.val=0 → act7 j.val=false := by decide +kernel
    have off := test rev ⟨_,by omega⟩ z
    have m : (n+q)%13=n%13 := by omega
    exact ((shape _).2.2 (by rw [m];exact off)).trans (by rw [m,(shape n).2.2 off])
  have off (rev : Bool) (j s : Nat) (_ : S s) (e : act7 (j%13)=false)
      (nz : phase act7 rev ((j+s)%13)≠0) (y : Nat) (eq : y+q=j+s) : g j≠g y := by
    have y0 : act7 (y%13)=true := by
      rw [show y%13=(j+s)%13 by omega]
      unfold phase at nz
      split at nz <;> first | assumption | contradiction
    have := (shape y).2.1.mp y0
    have l : ¬3≤g j := fun x => by have := (shape j).2.1.mpr x; simp_all
    omega
  rcases side with ⟨a,b⟩|⟨a,b⟩
  · exact by_columns sg hq mod safe (static false)
      (fun j s h e z => .inr (.inr (off false j s h e z))) (by unfold OrderTest;decide +kernel) a b
  · exact by_columns sg hq mod safe (static true)
      (fun j s h e z => .inr (.inr (off true j s h e z))) (by unfold OrderTest;decide +kernel) a b

def I4 (i : Nat) := [cell4 i]

theorem four {S : Rule} {g : Nat → Nat} {q M : Nat}
    (hs : Pos S) (sg : SG S g) (base : ∀ s ∈ F4, S s) (not7 : ¬S 7)
    (safe : ∀ s, S s → s%13 ∈ D4) (hq : 0<q) (mod : q%13=0)
    (side : (covered S q [6] ∧ finiteSide S q M [7]) ∨
            (covered S q [7] ∧ finiteSide S q M [6])) :
    (∀ n, g n=0 ↔ Height13.Four.profile n) ∧ Tail g q := by
  have sm (s) (h : S s) (l : s<13) : s ∈ F4 := by
    have u := safe s h
    have ne : s≠7 := fun e => not7 (e ▸ h)
    simp [Nat.mod_eq_of_lt l,D4] at u
    simp [F4]
    omega
  have tab := mask (P₀:=I4) (P:=P4) hs sg base sm safe (by unfold Test;decide +kernel)
  have shape (n : Nat) :
      (g n=0 ↔ Height13.Four.profile n) ∧ (act4 (n%13)=false → g n=cell4 (n%13)) := by
    have cert : ∀ j : Fin 13, ∀ v : Fin 5, v.val ∈ P4 j.val →
        (v.val=0 ↔ Height13.Four.profile j.val) ∧
        (act4 j.val=false → v.val=cell4 j.val ∧ v.val<4) := by decide +kernel
    have h := cert ⟨n%13,by omega⟩ ⟨_,by omega⟩ (tab n)
    simp only [Height13.Four.profile,Nat.mod_mod] at h ⊢
    refine ⟨by omega,?_⟩
    intro t
    have := h.2 t
    omega
  refine ⟨fun n => (shape n).1,?_⟩
  have static (rev : Bool) (n) (z : phase act4 rev (n%13)=0) : g (n+q)=g n := by
    have test : ∀ b : Bool, ∀ j : Fin 13, phase act4 b j.val=0 → act4 j.val=false := by decide +kernel
    have off := test rev ⟨_,by omega⟩ z
    have m : (n+q)%13=n%13 := by omega
    exact ((shape _).2 (by rw [m];exact off)).trans (by rw [m,(shape n).2 off])
  have off (rev : Bool) (j s : Nat) (hs' : S s) (e : act4 (j%13)=false)
      (nz : phase act4 rev ((j+s)%13)≠0) (y : Nat) (eq : y+q=j+s) : g j≠g y := by
    have sep : ∀ b : Bool, ∀ x : Fin 13, ∀ r ∈ D4,
        act4 x.val=false → phase act4 b ((x.val+r)%13)≠0 →
          ∀ v ∈ P4 x.val, v ∉ P4 ((x.val+r)%13) := by decide +kernel
    have h := sep rev ⟨_,by omega⟩ _ (safe s hs') e
    dsimp only at h
    rw [show (j%13+s%13)%13=(j+s)%13 by omega] at h
    intro bad
    apply h nz _ (tab j)
    rw [bad,show (j+s)%13=y%13 by omega]
    exact tab y
  rcases side with ⟨a,b⟩|⟨a,b⟩
  · exact by_columns sg hq mod safe (static false)
      (fun j s h e z => .inr (.inr (off false j s h e z))) (by unfold OrderTest;decide +kernel) a b
  · exact by_columns sg hq mod safe (static true)
      (fun j s h e z => .inr (.inr (off true j s h e z))) (by unfold OrderTest;decide +kernel) a b

end Rank
