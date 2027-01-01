import EastGap
namespace Dly
open PureGame PureGame.Rigidity Delay Seven ZSix
set_option maxHeartbeats 2400000
variable {S : Nat → Prop} {g : Nat → Nat} {a r b i j k m d n t h : Nat}

namespace Window

def Same (f : Nat → Nat) (d i j : Nat) :=
  ∀ t, 1≤t → t≤d → (t≤i ↔ t≤j) ∧ (t≤i → f (i-t)=f (j-t))

def State (g : Nat → Nat) (a r b i j : Nat) :=
  Same (X g) (max r b) i j ∧ Same (Y g) (max r b) i j ∧
  Same (Z g) (max a b) i j ∧ Same (W g) a i j

def Row (g : Nat → Nat) (i j : Nat) :=
  X g i=X g j ∧ Y g i=Y g j ∧ Z g i=Z g j ∧ W g i=W g j

theorem read {f d} (p : Same f d i j) (l : 1≤t) (u : t≤d) (k : Nat) :
    (t≤i ∧ f (i-t)=k) ↔ (t≤j ∧ f (j-t)=k) := by
  obtain ⟨m,n⟩ := p t l u
  exact ⟨fun e => ⟨m.mp e.1,(n e.1).symm.trans e.2⟩,
    fun e => ⟨m.mpr e.1,(n (m.mpr e.1)).trans e.2⟩⟩

theorem slide {f d} (p : Same f d i j) (e : f i=f j) : Same f d (i+1) (j+1) := by
  intro t l u
  by_cases m : t=1
  · simp [m,e]
  obtain ⟨w,y⟩ := p (t-1) (by omega) (by omega)
  rw [show i+1-t=i-(t-1) by omega,show j+1-t=j-(t-1) by omega]
  exact ⟨by omega,fun h => y (by omega)⟩

theorem forward (D : Game S g a r b) (p : State g a r b i j) :
    Row g i j ∧ State g a r b (i+1) (j+1) := by
  obtain ⟨x,y,z,w⟩ := p
  have := D.pa;have := D.pr;have := D.pb
  have f : X g i=X g j := by
    apply compare (D.mexX i) (D.mexX j)
    intro k
    exact or_congr (read z (by omega) (by omega) k) (read y (by omega) (by omega) k)
  have u : Y g i=Y g j := by
    apply compare (D.mexY i) (D.mexY j)
    intro k
    exact or_congr (or_congr (or_congr (by simp only [mark,f]) (read w (by omega) (by omega) k))
      (read z (by omega) (by omega) k)) (read x (by omega) (by omega) k)
  have v : Z g i=Z g j := by
    apply compare (D.mexZ i) (D.mexZ j)
    intro k
    exact or_congr (or_congr (or_congr (by simp only [mark,u]) (read w (by omega) (by omega) k))
      (read x (by omega) (by omega) k)) (read y (by omega) (by omega) k)
  have q : W g i=W g j := by
    apply compare (D.mexW i) (D.mexW j)
    intro k
    exact or_congr (or_congr (by simp only [mark,v]) (read y (by omega) (by omega) k))
      (read z (by omega) (by omega) k)
  exact ⟨⟨f,u,v,q⟩,slide x f,slide y u,slide z v,slide w q⟩

theorem future (D : Game S g a r b) (p : State g a r b i j) (n : Nat) :
    State g a r b (i+n) (j+n) ∧ Row g (i+n) (j+n) := by
  induction n with
  | zero => exact ⟨p,(forward D p).1⟩
  | succ n h =>
    have q := (forward D h.1).2
    exact ⟨q,(forward D q).1⟩

def depth (a r b : Nat) := max a (max r b)

/-- Compare exactly the successful delayed reads, using only available suffixes. -/
def Test (g : Nat → Nat) (a r b q : Nat) :=
  let d := depth a r b
  (∀ i, i<d → d≤i+max r b → X g (q+i)=X g i ∧ Y g (q+i)=Y g i) ∧
  (∀ i, i<d → d≤i+max a b → Z g (q+i)=Z g i) ∧
  (∀ i, i<d → d≤i+a → W g (q+i)=W g i)

theorem back {f : Nat → Nat} (u : d≤n) (p : ∀ i, i<n → n≤i+d → f (k+i)=f i) :
    Same f d n (k+n) := by
  intro t l hi
  refine ⟨by omega,fun _ => ?_⟩
  rw [show k+n-t=k+(n-t) by omega,p _ (by omega) (by omega)]

theorem heaps (D : Game S g a r b) (p : Row g i (k+i)) (c : Nat) (l : c<13) :
    g (13*i+c+13*k)=g (13*i+c) := by
  rw [Nat.add_comm k] at p
  obtain ⟨x,y,z,w⟩ := p
  rw [show 13*i+c+13*k=13*(i+k)+c by omega]
  exact fromRows D (i:=i) k ⟨x.symm,y.symm,z.symm,w.symm⟩ c l

theorem tailOfTest (D : Game S g a r b) (test : Test g a r b k) :
    From g (13*k) (13*depth a r b) := by
  let d := depth a r b
  obtain ⟨x,z,w⟩ := test
  have p : State g a r b d (k+d) :=
    ⟨back (by unfold d depth;omega) (fun i l t => (x i l t).1),
      back (by unfold d depth;omega) (fun i l t => (x i l t).2),
      back (by unfold d depth;omega) z,back (by unfold d depth;omega) w⟩
  intro n l
  change 13*d≤n at l
  have f := (future D p (n/13-d)).2
  rw [show k+d+(n/13-d)=k+n/13 by omega,show d+(n/13-d)=n/13 by omega] at f
  have e := heaps D f (n%13) (by omega)
  rwa [Nat.div_add_mod] at e

theorem checkPure (D : Game S g a r b) (pure0 : Pure g t) (pos : 0<k) :
    Test g a r b k ↔ Pure g (13*k) := by
  constructor
  · intro test
    have e := pull (show From g t 0 from fun i _ => pure0.2 i) pure0.1 (tailOfTest D test)
    exact ⟨by omega,fun i => e i (by omega)⟩
  intro p
  have eq (i c) : g (13*(k+i)+c)=g (13*i+c) := by
    rw [Nat.mul_add,Nat.add_assoc,Nat.add_comm,p.2]
  exact ⟨fun i _ _ => ⟨eq i 6,eq i 8⟩,fun i _ _ => eq i 10,fun i _ _ => eq i 12⟩

theorem checkZero (D : Game S g a r b) (pos : 0<k) :
    (∀ i, i<depth a r b → Row g i (k+i)) ↔ Pure g (13*k) := by
  constructor
  · intro f
    have t : Test g a r b k :=
      ⟨fun i l _ => ⟨(f i l).1.symm,(f i l).2.1.symm⟩,
        fun i l _ => (f i l).2.2.1.symm,fun i l _ => (f i l).2.2.2.symm⟩
    refine ⟨by omega,fun n => ?_⟩
    by_cases l : 13*depth a r b≤n
    · exact tailOfTest D t n l
    have e := heaps D (f (n/13) (by omega)) (n%13) (by omega)
    rwa [Nat.div_add_mod] at e
  intro p i _
  have eq (c) : g (13*i+c)=g (13*(k+i)+c) := by
    rw [Nat.mul_add,Nat.add_assoc,Nat.add_comm (13*k),p.2]
  exact ⟨eq 6,eq 8,eq 10,eq 12⟩
end Window
end Dly
