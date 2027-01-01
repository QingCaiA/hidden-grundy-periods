import Wave
namespace Dly
open PureGame PureGame.Rigidity Delay Seven ZSix
set_option maxHeartbeats 2400000
variable {S : Nat → Prop} {g : Nat → Nat} {a r b i j k m d n t h : Nat}

namespace Train
noncomputable section
variable {s u : Nat}

def start (g : Nat → Nat) (a r n : Nat) :=
  Nat.rec (motive:=fun _ => Nat) 0 (fun _ s =>
    s+(a+r+if Y g (s+a+r-1)=3 then 1 else 0)) n

theorem firstStart : start g a r 0=0 := rfl
theorem more (g a r n) : start g a r n+(a+r) ≤ start g a r (n+1) ∧
    start g a r (n+1) ≤ start g a r n+(a+r+1) := by
  simp only [start];split <;> omega

theorem atLeast (pr : 0<r) (g a n) : n≤start g a r n := by
  induction n with
  | zero => omega
  | succ n ih => have := more g a r n;omega

theorem mono (pr : 0<r) (g a) (l : i≤j) : start g a r i≤start g a r j := by
  induction j with
  | zero => rw [show i=0 by omega];omega
  | succ j ih =>
    by_cases p : i=j+1
    · rw [p];omega
    have := more g a r j
    have := ih (by omega);omega

theorem nextStart (pr : 0<r) (f : Block g a r (start g a r n) h) :
    start g a r (n+1)=start g a r n+span a r h := by
  let s := start g a r n
  have l := spanRange a r h
  have b := f.bound
  have y := f.yy (s+a+r-1) (by unfold s;omega) (by unfold s;omega)
  have p : Y g (s+a+r-1)=3 ↔ h=r := by unfold s at *;omega
  change s+(a+r+if Y g (s+a+r-1)=3 then 1 else 0)=s+span a r h
  simp only [p,span]

theorem initial (D : Mixed11 S g a r b) (ra : r<a) (p : k*(a+r+1)≤b)
    (i) (hi : i<k) : Block g a r (i*(a+r+1)) r := by
  let J := a+r+1
  let s := i*J
  have pr := D.hr
  have right : s+J≤b := by
    have e := Nat.mul_le_mul_right J hi
    rw [Nat.succ_mul] at e
    exact Nat.le_trans e p
  have sub (j) (l : s≤j) (h : j<s+J) :
      (X g j=3 ↔ j<s+a) ∧ (Y g j=3 ↔ s+a≤j ∧ j<s+a+r) ∧
      (Z g j=3 ↔ j<s+r) ∧ (W g j=3 ↔ s+r≤j ∧ j<s+a+r) := by
    have m : j%J=j-s := by
      calc
        j%J = ((j-s)+i*J)%J := by congr 1;unfold s at *;omega
        _ = j-s := by rw [Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (by omega)]
    have t := D.bitsBefore ra (i:=j) (by omega)
    change j%(a+r+1)=j-s at m
    dsimp only at t;rw [m] at t;omega
  have eq : span a r r=J := by simp [span,J]
  change Block g a r s r
  refine ⟨Nat.le_refl _,fun j l h => ?_,fun j l h => ?_,fun j l h => ?_,?_⟩
  · exact (sub j l (by omega)).1
  · exact (sub j l (by omega)).2.1
  · exact (sub j l (by omega)).2.2.1
  rw [eq];have := (sub (s+J-1) (by unfold J;omega) (by unfold J;omega)).2.2.2
  unfold J at *;omega

theorem earlyStart (D : Mixed11 S g a r b) (ra : r<a) (p : k*(a+r+1)≤b)
    (i) (hi : i≤k) : start g a r i=i*(a+r+1) := by
  induction i with
  | zero => rw [firstStart,Nat.zero_mul]
  | succ i ih =>
    have e := ih (by omega)
    have f := initial D ra p i hi
    rw [←e] at f
    rw [nextStart D.hr f,e,Nat.succ_mul];simp [span]

theorem waves (D : Mixed11 S g a r b) (ra : r<a) (pk : 0<k)
    (e : b=k*(a+r+1)+a+d) (wide : 2*r+1≤a+d) (dr : d+2≤r) (n : Nat) :
    ∃ h, Block g a r (start g a r n) h ∧
      (k≤n → start g a r n+a+h=start g a r (n-k)+b ∧ d≤h ∧ (k<n → d<h)) ∧
      (n<k → h=r) := by
  have pr := D.hr
  have few : k*(a+r+1)≤b := by omega
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases small : n<k
    · rw [earlyStart D ra few n (by omega)]
      exact ⟨r,initial D ra few n small,by intro;omega,fun _ => rfl⟩
    obtain ⟨j,p,prev,first⟩ := ih (n-1) (by omega)
    have eq := nextStart pr p
    rw [Nat.sub_add_cancel (by omega : 1≤n)] at eq
    have edge := rim pr ra p
    rw [←eq] at edge
    have data : ∃ h, h≤r ∧ start g a r n+a+h=start g a r (n-k)+b ∧
        d≤h ∧ (k<n → d<h) := by
      by_cases same : n=k
      · subst n
        rw [Nat.sub_self,firstStart,earlyStart D ra few k (by omega)]
        exact ⟨d,by omega,by omega,by omega,by intro;omega⟩
      obtain ⟨f,u,v⟩ := prev (by omega)
      have mv := more g a r (n-1-k)
      rw [show n-1-k+1=n-k by omega] at mv
      have rj := p.bound
      have strict : j=r ∨ d<j ∨ n=k+1 := by
        by_cases h : k<n-1
        · exact .inr (.inl (v h))
        omega
      have firstShift : n=k+1 → start g a r (n-k)=a+r+1 := by
        intro y;rw [show n-k=1 by omega,earlyStart D ra few _ pk,Nat.one_mul]
      refine ⟨start g a r (n-k)+b-(start g a r n+a),?_⟩
      by_cases m : n=k+1
      · have y := firstShift m
        rw [show n-1-k=0 by omega,firstStart] at f
        unfold span at eq;split at eq <;> omega
      unfold span at eq;split at eq <;> omega
    obtain ⟨h,bnd,re,low,gt⟩ := data
    refine ⟨h,forge D ra edge (t:=start g a r (n-k)) ?_,fun _ => ⟨re,low,gt⟩,by intro;omega⟩
    refine ⟨bnd,re,?_,.inr ?_⟩
    · by_cases z : n=k
      · left;rw [z,Nat.sub_self,firstStart]
      obtain ⟨w,f,_⟩ := ih (n-k-1) (by omega)
      have u := nextStart pr f
      rw [Nat.sub_add_cancel (by omega : 1≤n-k)] at u
      have := spanRange a r w
      exact .inr ⟨_,w,f,u,by omega⟩
    intro i l hi
    obtain ⟨w,f,_⟩ := ih (n-k) (by omega)
    have := spanRange a r w
    exact ⟨(f.xx _ l (by omega)).mpr (by omega),(f.zz _ l (by omega)).mpr hi⟩

theorem locate (pr : 0<r) (g a i) : ∃ n, start g a r n≤i ∧ i<start g a r (n+1) := by
  suffices ∀ j, i<start g a r j → ∃ n, start g a r n≤i ∧ i<start g a r (n+1) by
    exact this (i+1) (Nat.lt_of_lt_of_le (by omega) (atLeast pr _ _ _))
  intro j
  induction j with
  | zero => rw [firstStart];omega
  | succ j ih =>
    intro v
    rcases Nat.lt_or_ge i (start g a r j) with x|x
    · exact ih x
    exact ⟨j,x,v⟩

theorem impossible (D : Mixed11 S g a r b) (ra : r<a) (pk : 0<k)
    (e : b=k*(a+r+1)+a+d) (wide : 2*r+1≤a+d) (dr : d+2≤r) : False := by
  have pr := D.hr
  obtain ⟨p,large,_,q⟩ := copy D 1 (by decide) (start g a r k)
  let s := k*(a+r+1)
  have mid := earlyStart D ra (k:=k) (by omega) k (by omega)
  have sp : 0<s := Nat.mul_pos pk (by omega)
  have f : Block g a r s d := by
    obtain ⟨h,t,rh,_⟩ := waves D ra pk e wide dr k
    have z := (rh (Nat.le_refl k)).1
    rw [Nat.sub_self,firstStart] at z
    rw [mid,show h=d by omega] at t
    exact t
  have prv := initial D ra (k:=k) (by omega) (k-1) (by omega)
  have link : (k-1)*(a+r+1)+span a r r=s := by
    rw [show span a r r=a+r+1 by simp [span],←Nat.succ_mul,show (k-1).succ=k by omega]
  have rb := rim pr ra prv
  rw [link] at rb
  have z := (f.zz s (by omega) (by have := spanRange a r d;omega)).mpr (by omega)
  have no := rb.zz (s-1) (by omega) (by omega)
  have y : Y g (s+a+d)≠3 := by
    have := spanRange a r d;rw [Ne,f.yy _ (by omega) (by omega)];omega
  have cp (i c) : g (13*(p+i)+c)=g (13*i+c) := by
    rw [Nat.mul_add,Nat.add_assoc,Nat.add_comm,q.2]
  have zz : Z g (p+s)=3 := by unfold Z;rw [cp];exact z
  have nn : Z g (p+s-1)≠3 := by
    rw [show p+s-1=p+(s-1) by omega];unfold Z;rw [cp];exact no
  obtain ⟨n,l,h⟩ := locate pr g a (p+s)
  have kn : k<n := by
    by_cases c : n≤k
    · have := mono pr g a c
      have := more g a r n
      have v : a+r+1≤s := Nat.le_mul_of_pos_left _ pk
      omega
    omega
  obtain ⟨w,u,big,_⟩ := waves D ra pk e wide dr n
  rw [nextStart pr u] at h
  have z0 := (u.zz _ l h).mp zz
  have startAt : start g a r n=p+s := by
    by_cases t : start g a r n<p+s
    · exact False.elim (nn ((u.zz _ (by omega) (by omega)).mpr (by omega)))
    omega
  have gt := (big (by omega)).2.2 kn
  have m := spanRange a r w
  have late := (u.yy (p+(s+a+d)) (by omega) (by omega)).mpr ⟨by omega,by omega⟩
  unfold Y at late;rw [cp] at late;exact y late
end
end Train
end Dly
