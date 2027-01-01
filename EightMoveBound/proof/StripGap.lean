import Wall

namespace StripGap
open PureGame PureGame.Rigidity Delay Seven
set_option maxHeartbeats 2200000
variable {a b k r t i j n p : Nat} {S : Nat → Prop} {g : Nat → Nat}

def rule (a k r s : Nat) := s∈ten ∨ s=13*a-4 ∨ s=13*(a+k)-4 ∨ s=13*r+2 ∨ s=13*(r+k)+2
def x (g : Nat → Nat) (i : Nat) := g (13*i+6)=3
def y (g : Nat → Nat) (i : Nat) := g (13*i+8)=3
def z (g : Nat → Nat) (i : Nat) := g (13*i+10)=3
def w (g : Nat → Nat) (i : Nat) := g (13*i+12)=3

structure Rows (g : Nat → Nat) (a k r : Nat) : Prop where
  X : ∀ i, x g i ↔ ¬((a≤i ∧ z g (i-a)) ∨ (a+k≤i ∧ z g (i-(a+k))))
  Y : ∀ i, y g i ↔ ¬(x g i ∨ (r≤i ∧ x g (i-r)) ∨ (r+k≤i ∧ x g (i-(r+k))) ∨
    (a≤i ∧ w g (i-a)) ∨ (a+k≤i ∧ w g (i-(a+k))))
  Z : ∀ i, z g i ↔ ¬(y g i ∨ (r≤i ∧ y g (i-r)) ∨ (r+k≤i ∧ y g (i-(r+k))))
  W : ∀ i, w g i ↔ ¬(z g i ∨ (r≤i ∧ z g (i-r)) ∨ (r+k≤i ∧ z g (i-(r+k))))

theorem hit (D : Board S g) (c : Nat) (hc : Live c) (i) :
    g (13*i+c)=3 ↔ ¬∃ j u s, S s ∧ Live u ∧ 13*j+u+s=13*i+c ∧ g (13*j+u)=3 := by
  constructor
  · rintro e ⟨j,u,s,m,_,l,b⟩
    exact along D.mex m l (b.trans e.symm)
  intro h
  have z := (D.high (13*i+c)).mpr (by unfold Live at *;omega)
  exact Nat.le_antisymm (Nat.le_of_not_gt
    (fun b => h (D.reach (i:=i) (r:=c) (by unfold Live at hc;omega) (Nat.le_refl _) b))) z

theorem data (ha : 0<a) (hk : 0<k) (hr : 0<r) (sg : IsSG (rule a k r) g)
    (pu : Pure g p) : Rows g a k r := by
  have pos : Positive (rule a k r) := by intro s h;simp [rule,ten] at h;omega
  have sf : Avoids (rule a k r) [0,1,6,7,12] := by
    intro s m;simp [rule,ten] at m;simp;omega
  have pr : ∃ A ∈ choices7, Prefix (rule a k r) A := by
    by_cases h : a=1
    · refine ⟨[10,9,8,5,3,2],by decide,fun s l => ?_⟩
      simp [rule,ten];omega
    refine ⟨ten,by decide,fun s l => ?_⟩
    simp [rule,ten];omega
  obtain ⟨A,c,h⟩ := pr
  have D := makeBoard pos sg c h sf pu
  constructor
  · intro i
    unfold x z
    rw [hit D 6 (by unfold Live;decide)]
    apply not_congr
    constructor
    · rintro ⟨j,u,s,m,l,e,v⟩
      simp [rule,ten] at m;unfold Live at l
      rcases (show u=10 ∧ ((a≤i ∧ j=i-a) ∨ (a+k≤i ∧ j=i-(a+k))) by omega)
        with ⟨rfl,⟨b,rfl⟩|⟨b,rfl⟩⟩
      · exact .inl ⟨b,v⟩
      exact .inr ⟨b,v⟩
    rintro (⟨l,e⟩|⟨l,e⟩)
    · exact ⟨_,10,13*a-4,by simp [rule],by unfold Live;decide,by omega,e⟩
    exact ⟨_,10,13*(a+k)-4,by simp [rule],by unfold Live;decide,by omega,e⟩
  · intro i
    unfold y x w
    rw [hit D 8 (by unfold Live;decide)]
    apply not_congr
    constructor
    · rintro ⟨j,u,s,m,l,e,v⟩
      simp [rule,ten] at m;unfold Live at l
      rcases (show (u=6 ∧ (j=i ∨ (r≤i ∧ j=i-r) ∨ (r+k≤i ∧ j=i-(r+k)))) ∨
          (u=12 ∧ ((a≤i ∧ j=i-a) ∨ (a+k≤i ∧ j=i-(a+k)))) by omega)
        with ⟨rfl,rfl|⟨b,rfl⟩|⟨b,rfl⟩⟩|⟨rfl,⟨b,rfl⟩|⟨b,rfl⟩⟩
      · exact .inl v
      · exact .inr (.inl ⟨b,v⟩)
      · exact .inr (.inr (.inl ⟨b,v⟩))
      · exact .inr (.inr (.inr (.inl ⟨b,v⟩)))
      exact .inr (.inr (.inr (.inr ⟨b,v⟩)))
    rintro (e|⟨l,e⟩|⟨l,e⟩|⟨l,e⟩|⟨l,e⟩)
    · exact ⟨_,6,2,.inl (by decide),by unfold Live;decide,by omega,e⟩
    · exact ⟨_,6,13*r+2,by simp [rule],by unfold Live;decide,by omega,e⟩
    · exact ⟨_,6,13*(r+k)+2,by simp [rule],by unfold Live;decide,by omega,e⟩
    · exact ⟨_,12,13*a-4,by simp [rule],by unfold Live;decide,by omega,e⟩
    exact ⟨_,12,13*(a+k)-4,by simp [rule],by unfold Live;decide,by omega,e⟩
  · intro i
    unfold z y
    rw [hit D 10 (by unfold Live;decide)]
    apply not_congr
    constructor
    · rintro ⟨j,u,s,m,l,e,v⟩
      simp [rule,ten] at m;unfold Live at l
      rcases (show u=8 ∧ (j=i ∨ (r≤i ∧ j=i-r) ∨ (r+k≤i ∧ j=i-(r+k))) by omega)
        with ⟨rfl,rfl|⟨b,rfl⟩|⟨b,rfl⟩⟩
      · exact .inl v
      · exact .inr (.inl ⟨b,v⟩)
      exact .inr (.inr ⟨b,v⟩)
    rintro (e|⟨l,e⟩|⟨l,e⟩)
    · exact ⟨_,8,2,.inl (by decide),by unfold Live;decide,by omega,e⟩
    · exact ⟨_,8,13*r+2,by simp [rule],by unfold Live;decide,by omega,e⟩
    exact ⟨_,8,13*(r+k)+2,by simp [rule],by unfold Live;decide,by omega,e⟩
  intro i
  unfold w z
  rw [hit D 12 (by unfold Live;decide)]
  apply not_congr
  constructor
  · rintro ⟨j,u,s,m,l,e,v⟩
    simp [rule,ten] at m;unfold Live at l
    rcases (show u=10 ∧ (j=i ∨ (r≤i ∧ j=i-r) ∨ (r+k≤i ∧ j=i-(r+k))) by omega)
      with ⟨rfl,rfl|⟨b,rfl⟩|⟨b,rfl⟩⟩
    · exact .inl v
    · exact .inr (.inl ⟨b,v⟩)
    exact .inr (.inr ⟨b,v⟩)
  rintro (e|⟨l,e⟩|⟨l,e⟩)
  · exact ⟨_,10,2,.inl (by decide),by unfold Live;decide,by omega,e⟩
  · exact ⟨_,10,13*r+2,by simp [rule],by unfold Live;decide,by omega,e⟩
  exact ⟨_,10,13*(r+k)+2,by simp [rule],by unfold Live;decide,by omega,e⟩

end StripGap
