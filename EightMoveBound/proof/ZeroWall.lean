import Mixed11
import FourTapes
namespace Dly
open PureGame PureGame.Rigidity Delay Seven ZSix Zones
set_option maxHeartbeats 2000000

def steps (a r b : Nat) := [2,3,5,8,11,13*a-4,13*r+4,13*b+2]
abbrev Table (S : Nat → Prop) (a r b : Nat) :=
  Oct.Pieces S eleven a (13*r+4) (13*b+2)

/-- Only ordinary play. There is no period hypothesis here. -/
structure Game (S : Nat → Prop) (g : Nat → Nat) (a r b : Nat) : Prop where
  pa : 0<a
  pr : 0<r
  pb : 0<b
  tab : Table S a r b
  sg : IsSG S g

variable {S : Nat → Prop} {g : Nat → Nat} {a r b i j k c : Nat}

theorem legal (ha : 0<a) (hr : 0<r) (hb : 0<b) :
    (steps a r b).Nodup ∧ (steps a r b).length=8 ∧
    Positive (mem (steps a r b)) ∧ Table (mem (steps a r b)) a r b := by
  refine ⟨?_,rfl,?_,?_⟩
  · simp [steps];omega
  · intro s h;simp [mem,steps] at h;omega
  intro s;simp [mem,steps,eleven];omega

namespace Game
variable (D : Game S g a r b)
include D
theorem pos : Positive S := by
  intro s h;have := (D.tab _).mp h;have := D.pa;have := D.pr;have := D.pb
  simp [eleven] at *;omega

theorem info : (∀ n, min (g n) 4 ∈ P7 (n%13)) ∧
    (∀ n, 3≤g n ↔ Live (n%13)) ∧
    (∀ n, ¬Live (n%13) → g n=get block7 (n%13)) := by
  have pa := D.pa;have pr := D.pr;have pb := D.pb
  have sf : Avoids S [0,1,6,7,12] := by
    intro t m;have := (D.tab t).mp m;simp [eleven] at this;simp;omega
  have pre : ∃ A ∈ choices7, Prefix S A := by
    by_cases w : a=1
    · refine ⟨[11,9,8,5,3,2],by decide,fun t ht => ?_⟩
      rw [D.tab];simp [eleven];omega
    refine ⟨[11,8,5,3,2],by decide,fun t ht => ?_⟩
    rw [D.tab];simp [eleven];omega
  obtain ⟨A,m,hp⟩ := pre
  have u := base7 m hp sf
  have pal := palette (by decide) D.pos D.sg (word_of_prefix D.pos D.sg hp (verify7 A m))
    u.1 u.2 (test7 A m)
  have low (n) (h : ¬Live (n%13)) : g n=get block7 (n%13) ∧ g n<3 := by
    have aux : ∀ t : Fin 13, ¬(t.val=6 ∨ t.val=8 ∨ t.val=10 ∨ t.val=12) →
        get block7 t.val < 3 := by decide +kernel
    have bound : get block7 (n%13)<3 := aux ⟨_,by omega⟩ h
    have z := pal n
    unfold Live at h;simp [P7,h] at z;omega
  refine ⟨pal,fun n => ?_,fun n h => (low n h).1⟩
  by_cases h : Live (n%13)
  · have z := pal n
    unfold Live at h ⊢;simp [P7,h] at z
    exact ⟨fun _ => h,fun _ => by omega⟩
  have z := low n h;exact ⟨fun _ => False.elim (by omega),fun u => False.elim (h u)⟩

theorem losses : ∀ n, g n=0 ↔ n%13=0 ∨ n%13=1 ∨ n%13=7 := by
  intro n
  by_cases h : Live (n%13)
  · have := (D.info.2.1 n).mpr h;unfold Live at h;omega
  rw [D.info.2.2 n h]
  exact (show ∀ t : Fin 13, get block7 t.val=0 ↔ t.val=0 ∨ t.val=1 ∨ t.val=7
    by decide +kernel) ⟨_,by omega⟩

theorem mixed {p} (pu : Pure g p) : Mixed11 S g a r b := by
  have d := D.info
  have ha := D.pa;have hr := D.pr;have hb := D.pb
  refine ⟨⟨⟨D.pos,D.sg,(D.tab 2).mpr (.inl (by decide)),?_,d.2.1,⟨p,pu⟩⟩,d.1⟩,
    ⟨ha,(D.tab _).mpr (.inr (.inl rfl)),?_⟩,hr,hb,D.tab⟩
  · intro s h;have := (D.tab s).mp h;simp [eleven] at this;simp;omega
  intro s h e;have := (D.tab s).mp h;simp [eleven] at this;omega
end Game

def Mex (k : Nat) (p : Nat → Prop) :=
  3≤k ∧ ¬p k ∧ ∀ v, 3≤v → v<k → p v
theorem compare {m n} {p t : Nat → Prop} (x : Mex m p) (y : Mex n t)
    (same : ∀ k, p k ↔ t k) : m=n := by
  rcases Nat.lt_trichotomy m n with lt|eq|gt
  · exact False.elim (x.2.1 ((same m).mpr (y.2.2 m x.1 lt)))
  · exact eq
  exact False.elim (y.2.1 ((same n).mp (x.2.2 n y.1 gt)))

def mark (f : Nat → Nat) : Label := fun i n => f i=n
def Inbound (S : Nat → Prop) (g : Nat → Nat) (i c k : Nat) :=
  ∃ n s, g n=k ∧ S s ∧ n+s=13*i+c

namespace Game
variable (D : Game S g a r b)
include D

theorem reduced (hc : Live c) {p : Nat → Prop}
    (hit : ∀ k, 3≤k → (Inbound S g i c k ↔ p k)) : Mex (g (13*i+c)) p := by
  have hi := (D.info.2.1 (13*i+c)).mpr (by unfold Live at *;omega)
  refine ⟨hi,?_,?_⟩
  · intro e;obtain ⟨n,s,v,m,h⟩ := (hit _ hi).mpr e
    exact along D.sg m h v
  intro k l u
  obtain ⟨s,m,h,v⟩ := (D.sg _).2 _ u
  exact (hit k l).mp ⟨_,s,v,m,Nat.sub_add_cancel h⟩

theorem source (lo : 3≤k) (f : Inbound S g i c k) :
    ∃ j d s, g (13*j+d)=k ∧ Live d ∧
      (s=2 ∨ s=3 ∨ s=5 ∨ s=8 ∨ s=11 ∨ s=13*a-4 ∨ s=13*r+4 ∨ s=13*b+2) ∧
      13*j+d+s=13*i+c := by
  obtain ⟨n,s,e,m,h⟩ := f
  refine ⟨n/13,n%13,s,by rwa [Nat.div_add_mod],(D.info.2.1 n).mp (by omega),?_,
    by rwa [Nat.div_add_mod]⟩
  have := (D.tab s).mp m;simp [eleven] at this;omega

theorem link {d s} (e : g (13*j+d)=k)
    (m : s=2 ∨ s=11 ∨ s=13*a-4 ∨ s=13*r+4 ∨ s=13*b+2) (h : 13*j+d+s=13*i+c) :
    Inbound S g i c k := by
  refine ⟨_,s,e,(D.tab _).mpr ?_,h⟩
  simp [eleven];omega

theorem mexX (i : Nat) : Mex (X g i) ((join (lag a (mark (Z g))) (lag 1 (mark (Y g)))) i) := by
  apply D.reduced (by unfold Live;decide)
  intro k lo
  have := D.pa;have := D.pr;have := D.pb
  simp only [join,lag,mark,Y,Z]
  constructor
  · intro f
    obtain ⟨j,e,s,m,h,t,w⟩ := D.source lo f
    unfold Live at h
    have tag : (a≤i ∧ 13*j+e=13*(i-a)+10) ∨ (1≤i ∧ 13*j+e=13*(i-1)+8) := by omega
    rcases tag with ⟨_,l⟩|⟨_,l⟩ <;> rw [l] at m <;> omega
  rintro (⟨l,f⟩|⟨l,f⟩)
  · exact D.link (s:=13*a-4) f (by omega) (by omega)
  · exact D.link (s:=11) f (by omega) (by omega)

theorem mexY (i : Nat) : Mex (Y g i) ((join (join (join (mark (X g)) (lag a (mark (W g)))) (lag 1 (mark (Z g)))) (lag b (mark (X g)))) i) := by
  apply D.reduced (by unfold Live;decide)
  intro k lo
  have := D.pa;have := D.pr;have := D.pb
  simp only [join,lag,mark,X,W,Z]
  constructor
  · intro f
    obtain ⟨j,e,s,m,h,t,w⟩ := D.source lo f
    unfold Live at h
    have tag : 13*j+e=13*i+6 ∨ (a≤i ∧ 13*j+e=13*(i-a)+12) ∨ (1≤i ∧ 13*j+e=13*(i-1)+10) ∨ (b≤i ∧ 13*j+e=13*(i-b)+6) := by omega
    rcases tag with l|⟨_,l⟩|⟨_,l⟩|⟨_,l⟩ <;> rw [l] at m <;> omega
  rintro (((f|⟨l,f⟩)|⟨l,f⟩)|⟨l,f⟩)
  · exact D.link (s:=2) f (by omega) (by omega)
  · exact D.link (s:=13*a-4) f (by omega) (by omega)
  · exact D.link (s:=11) f (by omega) (by omega)
  · exact D.link (s:=13*b+2) f (by omega) (by omega)

theorem mexZ (i : Nat) : Mex (Z g i) ((join (join (join (mark (Y g)) (lag 1 (mark (W g)))) (lag r (mark (X g)))) (lag b (mark (Y g)))) i) := by
  apply D.reduced (by unfold Live;decide)
  intro k lo
  have := D.pa;have := D.pr;have := D.pb
  simp only [join,lag,mark,Y,W,X]
  constructor
  · intro f
    obtain ⟨j,e,s,m,h,t,w⟩ := D.source lo f
    unfold Live at h
    have tag : 13*j+e=13*i+8 ∨ (1≤i ∧ 13*j+e=13*(i-1)+12) ∨ (r≤i ∧ 13*j+e=13*(i-r)+6) ∨ (b≤i ∧ 13*j+e=13*(i-b)+8) := by omega
    rcases tag with l|⟨_,l⟩|⟨_,l⟩|⟨_,l⟩ <;> rw [l] at m <;> omega
  rintro (((f|⟨l,f⟩)|⟨l,f⟩)|⟨l,f⟩)
  · exact D.link (s:=2) f (by omega) (by omega)
  · exact D.link (s:=11) f (by omega) (by omega)
  · exact D.link (s:=13*r+4) f (by omega) (by omega)
  · exact D.link (s:=13*b+2) f (by omega) (by omega)

theorem mexW (i : Nat) : Mex (W g i) ((join (join (mark (Z g)) (lag r (mark (Y g)))) (lag b (mark (Z g)))) i) := by
  apply D.reduced (by unfold Live;decide)
  intro k lo
  have := D.pa;have := D.pr;have := D.pb
  simp only [join,lag,mark,Z,Y]
  constructor
  · intro f
    obtain ⟨j,e,s,m,h,t,w⟩ := D.source lo f
    unfold Live at h
    have tag : 13*j+e=13*i+10 ∨ (r≤i ∧ 13*j+e=13*(i-r)+8) ∨ (b≤i ∧ 13*j+e=13*(i-b)+10) := by omega
    rcases tag with l|⟨_,l⟩|⟨_,l⟩ <;> rw [l] at m <;> omega
  rintro ((f|⟨l,f⟩)|⟨l,f⟩)
  · exact D.link (s:=2) f (by omega) (by omega)
  · exact D.link (s:=13*r+4) f (by omega) (by omega)
  · exact D.link (s:=13*b+2) f (by omega) (by omega)
end Game
end Dly
