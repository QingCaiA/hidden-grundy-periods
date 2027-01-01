import ZeroWall
import PeriodCert
namespace Dly
open PureGame PureGame.Rigidity Delay Seven ZSix Zones
set_option maxHeartbeats 2000000
variable {S : Nat → Prop} {g : Nat → Nat} {a r b i n : Nat}
variable {x y z w : Label}

theorem lagAt {d : Nat} (pos : 0<d) (e : ∀ j, j<i → x j=y j) :
    lag d x i=lag d y i := by
  funext k
  by_cases h : d≤i
  · simp only [lag,e _ (by omega : i-d<i)]
  simp [lag,h]

theorem added (a : x i=y i) (b : z i=w i) : join x z i = join y w i := by
  funext k;simp only [join,a,b]

theorem step {k : Nat} {f : Nat → Prop} (m : Mex k f) (h : Law n x y)
    (lt : i<n+n) (e : f=twice n y i) : (fun j => k=j)=twice n x i := by
  have test (j) (a : twice n x i j) : k=j :=
    compare m (h.2 i j a) (by rw [e];exact fun _ => Iff.rfl)
  funext j;apply propext
  constructor
  · intro ej
    obtain ⟨v,w⟩ := present h lt
    rwa [ej.symm,test v w]
  exact test j

theorem realize (D : Game S g a r b) (M : Model a r b n x y z w) (i : Nat) (lt : i<n+n) :
    mark (X g) i = twice n x i ∧ mark (Y g) i = twice n y i ∧
    mark (Z g) i = twice n z i ∧ mark (W g) i = twice n w i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    have ihX (j) (u : j<i) := (ih j u (by omega)).1
    have ihY (j) (u : j<i) := (ih j u (by omega)).2.1
    have ihZ (j) (u : j<i) := (ih j u (by omega)).2.2.1
    have ihW (j) (u : j<i) := (ih j u (by omega)).2.2.2
    have pa := D.pa;have pr := D.pr;have pb := D.pb
    have hX : mark (X g) i = twice n x i := by
      apply step (D.mexX i) M.X lt
      rw [both,move,move]
      exact added (lagAt (d:=a) (by omega) ihZ) (lagAt (d:=1) (by omega) ihY)
    have hY : mark (Y g) i = twice n y i := by
      apply step (D.mexY i) M.Y lt
      rw [both,both,both,move,move,move]
      exact added (added (added (hX) (lagAt (d:=a) (by omega) ihW)) (lagAt (d:=1) (by omega) ihZ)) (lagAt (d:=b) (by omega) ihX)
    have hZ : mark (Z g) i = twice n z i := by
      apply step (D.mexZ i) M.Z lt
      rw [both,both,both,move,move,move]
      exact added (added (added (hY) (lagAt (d:=1) (by omega) ihW)) (lagAt (d:=r) (by omega) ihX)) (lagAt (d:=b) (by omega) ihY)
    have hW : mark (W g) i = twice n w i := by
      apply step (D.mexW i) M.W lt
      rw [both,both,move,move]
      exact added (added (hZ) (lagAt (d:=r) (by omega) ihY)) (lagAt (d:=b) (by omega) ihZ)
    exact ⟨hX,hY,hZ,hW⟩

theorem rows {f : Nat → Nat} (h : Law n x y) (lt : i<n)
    (e : mark f i=twice n x i) (e' : mark f (i+n)=twice n x (i+n)) :
    f (i+n)=f i := by
  obtain ⟨k,m⟩ := h.1 i lt
  have z : mark f i k := by rw [e];exact .inl m
  have z' : mark f (i+n) k := by rw [e'];exact .inr ⟨by omega,by rwa [Nat.add_sub_cancel]⟩
  exact Eq.trans z' (Eq.symm z)

theorem fromRows (D : Game S g a r b) (k : Nat)
    (e : X g (i+k)=X g i ∧ Y g (i+k)=Y g i ∧ Z g (i+k)=Z g i ∧ W g (i+k)=W g i)
    (c : Nat) (hc : c<13) : g (13*(i+k)+c)=g (13*i+c) := by
  by_cases h : Live c
  · rcases h with rfl|rfl|rfl|rfl
    · exact e.1
    · exact e.2.1
    · exact e.2.2.1
    exact e.2.2.2
  have f (j : Nat) : g (13*j+c)=get block7 c := by
    have eq : (13*j+c)%13=c := by omega
    rw [D.info.2.2 _ (by rwa [eq]),eq]
  rw [f,f]

theorem pureModel (D : Game S g a r b) (M : Model a r b n x y z w)
    (size : a+r+b+1=n) : Pure g (13*n) := by
  have pa := D.pa;have pr := D.pr;have pb := D.pb
  have bound (s) (h : S s) : s≤13*n := by
    have := (D.tab s).mp h;simp [eleven] at this;omega
  refine ⟨by omega,fun t => (SGCert.window (a:=0) (q:=13*n) D.pos D.sg bound).mp ?_ t (by omega)⟩
  intro t _ lt
  let i := t/13
  have early : i<n := by unfold i;omega
  obtain ⟨u,v,s,f⟩ := realize D M i (by omega)
  obtain ⟨u',v',s',f'⟩ := realize D M (i+n) (by omega)
  have m := fromRows D (i:=i) n ⟨rows M.X early u u',rows M.Y early v v',
    rows M.Z early s s',rows M.W early f f'⟩ (t%13) (by omega)
  rw [show 13*(i+n)+t%13=t+13*n by unfold i;omega,show 13*i+t%13=t by unfold i;omega] at m
  exact m

theorem fromBook {c : Book} (D : Game S g a r b) (u v : Nat) (ok : c.ok=true)
    (ea : ev u v c.a=a) (er : ev u v c.r=r) (eb : ev u v c.b=b)
    (size : a+r+b+1=ev u v c.q) : Pure g (13*(a+r+b+1)) := by
  have h := model u v ok
  rw [ea,er,eb] at h
  rw [size]
  exact pureModel D h size
end Dly
