import Sampler9
import Projection9

namespace Ninth.Five
open Zones Ninth.Sample PureGame Delay
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000

def cut (a b : Nat) : Cut := ⟨0,a,2*a+b⟩
def A := cut 1 0
def B := cut 1 1
def R := cut 2 0
def T := cut 2 1
def P := cut 10 3
def finish := cut 12 4
def tape : Strip :=
  [(A,1),(R,2),(T,3),(cut 3 0,1),(cut 3 1,4),(cut 4 0,2),
   (cut 4 1,5),(cut 5 1,1),(cut 5 2,6),(cut 6 1,2),(cut 6 2,4),
   (cut 7 1,1),(cut 7 2,7),(cut 8 2,2),(cut 9 2,1),(cut 9 3,8),
   (cut 10 2,2),(P,9),(cut 11 3,1),(cut 12 3,2),(finish,3)]

def digit (t r : Nat) :=
  let c := match t with
    | 1 => 3434
    | 2 => 4343
    | 3 => 5634
    | 4 => 5656
    | 5 => 4345
    | 6 => 5343
    | 7 => 3456
    | 8 => 5653
    | 9 => 4565
    | _ => 0
  if r=6 then c/1000 else if r=8 then c/100%10 else if r=10 then c/10%10 else c%10

def menu (t a b r s c v : Nat) :=
  ((c=6 ∨ c=8) ∧ (digit a (c+4)=v ∨ digit b (c+4)=v)) ∨
  (8≤c ∧ (digit t (c-2)=v ∨ digit r (c-2)=v ∨ digit s (c-2)=v))

def ok (t a b r s : Nat) :=
  ∀ c∈[6,8,10,12], 3≤digit t c ∧ digit t c≤6 ∧ ¬menu t a b r s c (digit t c) ∧
    ∀ v∈[3,4,5], v<digit t c → menu t a b r s c v

def code (u v i : Nat) := scan u v i tape
def readAt (u v i : Nat) (d : Cut) :=
  if ev u v d≤i then code u v (i-ev u v d) else 0

def valid (u v i : Nat) := ok (code u v i) (readAt u v i A)
    (readAt u v i B) (readAt u v i R) (readAt u v i T)

instance (u v i : Nat) : Decidable (valid u v i) := by
  unfold valid ok menu
  infer_instance

def keys := cuts tape zero ++ (cuts tape A ++ (cuts tape B ++ (cuts tape R ++ cuts tape T)))
theorem order : ordered keys finish=true := by decide +kernel
theorem reference : ∀ i : Fin 40, valid 1 1 i.val := by decide +kernel

theorem chart {u v i : Nat} (hi : i<ev u v finish) : valid u v i := by
  obtain ⟨j,h,z⟩ := sample order u v i hi (by decide)
  have e : code u v i=code 1 1 j := by
    have t := scanEq (s:=tape) (d:=zero) (u:=u) (v:=v) (i:=i) (j:=j)
      (fun a m => z a (List.mem_append_left _ m)) (by simp [ev,zero])
    simpa [code,ev,zero,atRef] using t
  have d (w) (m : cuts tape w ⊆ keys) : readAt u v i w=readAt 1 1 j w :=
    backEq (fun a n => z a (m n))
  unfold valid
  rw [e,d A (by intro x hx;simp [keys,hx]),d B (by intro x hx;simp [keys,hx]),
    d R (by intro x hx;simp [keys,hx]),d T (by intro x hx;simp [keys,hx])]
  exact reference ⟨j,h⟩

theorem repeatCode {u v i : Nat} (hi : i<ev u v T) :
    code u v (i+ev u v P)=code u v i := by
  have c : ev u v finish=ev u v P+ev u v T := by simp [ev,finish,P,T,cut];omega
  have b : i+ev u v P<ev u v finish := by omega
  obtain ⟨j,h,z⟩ := sample order u v (i+ev u v P) b (by decide)
  have e : code u v (i+ev u v P)=code 1 1 j := by
    simpa [code,ev,zero,atRef] using
      (scanEq (s:=tape) (d:=zero) (u:=u) (v:=v) (i:=i+ev u v P) (j:=j)
        (fun a m => z a (List.mem_append_left _ m)) (by simp [ev,zero]))
  have w := z P (List.mem_append_left _ (List.mem_cons_of_mem _ (by
    apply List.mem_map.mpr
    exact ⟨(P,9),by simp [tape],rfl⟩)))
  have l : 33≤j := by change _ ↔ j<33 at w;omega
  have a := z (cut 11 3) (List.mem_append_left _ (List.mem_cons_of_mem _ (by
    apply List.mem_map.mpr
    exact ⟨(cut 11 3,1),by simp [tape],rfl⟩)))
  have f := z (cut 12 3) (List.mem_append_left _ (List.mem_cons_of_mem _ (by
    apply List.mem_map.mpr
    exact ⟨(cut 12 3,2),by simp [tape],rfl⟩)))
  have check : ∀ d : Fin 40, 33≤d.val →
      code 1 1 d.val = if d.val<36 then 1 else if d.val<39 then 2 else 3 := by decide +kernel
  rw [e,check ⟨j,h⟩ l]
  change _ ↔ j<36 at a
  change _ ↔ j<39 at f
  simp only [code,tape,Sample.step,ite_eq_left hi]
  simp only [ev,A,R,T,P,cut] at a f hi ⊢
  have c1 : (i < 0 + 1 * u + (2 * 1 + 0) * v) ↔ j<36 := by omega
  have c2 : (i < 0 + 2 * u + (2 * 2 + 0) * v) ↔ j<39 := by omega
  simp only [c1,c2]

end
end Ninth.Five
