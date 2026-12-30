import Stretch
namespace Delay
open PureGame

abbrev Table := Nat → Nat → Nat
def eval (B : Nat) (V : Table) (L : Nat → Nat) (n : Nat) := V (L (n/B)) (n%B)
def rule (F : List Nat) (M s : Nat) := s∈F ∨ s=M
def rd (V : Table) (x c v : Nat) := x ≠ 0 ∧ V x c = v
def near (B : Nat) (V : Table) (t : Frame) (r s v : Nat) :=
  if s≤r then rd V t.1 (r-s) v else rd V t.2.1 (B+r-s) v
def far (B D : Nat) (V : Table) (t : Frame) (r v : Nat) :=
  if r+D<B then rd V t.2.2.1 (r+D) v else rd V t.2.2.2 (r+D-B) v
def hit (B D : Nat) (F : List Nat) (V : Table) (t : Frame) (r v : Nat) :=
  (∃ s ∈ F, near B V t r s v) ∨ far B D V t r v

def Local (B D H : Nat) (F : List Nat) (V : Table) (t : Frame) : Prop :=
  ∀ r : Fin B, let e := V t.1 r.val
               e ≤ H ∧ ¬ hit B D F V t r.val e ∧
               ∀ v : Fin H, v.val < e → hit B D F V t r.val v.val

def Checks (B D H : Nat) (F : List Nat) (V : Table) (T : List Frame) :=
  (∀ s ∈ F, 0<s ∧ s<B) ∧ ∀ t ∈ T, Local B D H F V t

noncomputable instance (B D H : Nat) (F : List Nat) (V : Table) (T : List Frame) :
    Decidable (Checks B D H F V T) := by
  unfold Checks Local hit near far rd
  dsimp only
  infer_instance

theorem index {B i r} (V : Table) (L) (hr : r<B) :
    eval B V L (B*i+r)=V (L i) r := by
  unfold eval
  rw [Nat.mul_add_mod,Nat.mod_eq_of_lt hr,Nat.add_comm (B*i),Nat.add_mul_div_left _ _ (by omega),
      Nat.div_eq_of_lt hr,Nat.zero_add]

theorem backward {B n c i q s : Nat} {V : Table} {L : Nat → Nat} (live : ∀ x, L x≠0)
    (hc : c<B) (eq : n+B*q=B*i+c+s) (v : Nat) :
    rd V (back L i q) c v ↔ s≤n ∧ eval B V L (n-s)=v := by
  unfold rd back
  by_cases h : q≤i
  · have lo := Nat.mul_le_mul_left B h
    have e : n-s=B*(i-q)+c := by rw [Nat.mul_sub];omega
    rw [ite_eq_left h,e,index V L hc]
    exact ⟨fun w => ⟨by omega,w.2⟩,fun w => ⟨live _,w.2⟩⟩
  have t := Nat.mul_le_mul_left B (show i+1≤q by omega)
  rw [Nat.mul_succ] at t
  rw [ite_eq_right h]
  omega

theorem reached {B D q i r : Nat} {F V L} (hd : D<B) (hq : 0<q) (hr : r<B)
    (hf : ∀ s ∈ F, 0<s ∧ s<B) (live : ∀ x, L x≠0) (v : Nat) :
    hit B D F V (frame L i q) r v ↔
      ∃ s, rule F (B*q-D) s ∧ s≤B*i+r ∧ eval B V L (B*i+r-s)=v := by
  have aux (s) (sm : s ∈ F) :
      near B V (frame L i q) r s v ↔ s≤B*i+r ∧ eval B V L (B*i+r-s)=v := by
    have t := hf _ sm
    unfold near frame
    split
    · simp only [rd,live,ne_eq,not_false_eq_true,true_and]
      rw [show B*i+r-s=B*i+(r-s) by omega,index V L (by omega)]
      simp [show s≤B*i+r by omega]
    · exact backward live (by omega) (by rw [Nat.mul_one];omega) v
  have l : far B D V (frame L i q) r v ↔
      B*q-D≤B*i+r ∧ eval B V L (B*i+r-(B*q-D))=v := by
    have t := Nat.le_mul_of_pos_right B hq
    unfold far frame
    split
    · exact backward live (by omega) (by omega) v
    · exact backward live (by omega) (by rw [Nat.mul_succ];omega) v
  unfold hit
  rw [l]
  constructor
  · rintro (⟨s,sm,e⟩|e)
    · exact ⟨s,.inl sm,(aux s sm).mp e⟩
    exact ⟨_,.inr rfl,e⟩
  · rintro ⟨s,h|h,e⟩
    · exact .inl ⟨s,h,(aux s h).mpr e⟩
    subst s
    exact .inr e

theorem certify {B D H q F V L T} (hd : D<B) (hq : 0<q)
    (live : ∀ x, L x≠0) (context : ∀ i, frame L i q ∈ T)
    (cert : Checks B D H F V T) : IsSG (rule F (B*q-D)) (eval B V L) := by
  suffices each : ∀ i r, r<B →
      (∀ s, rule F (B*q-D) s → s≤B*i+r → eval B V L (B*i+r-s) ≠ eval B V L (B*i+r)) ∧
      ∀ v, v < eval B V L (B*i+r) → ∃ s, rule F (B*q-D) s ∧ s≤B*i+r ∧ eval B V L (B*i+r-s)=v by
    intro n
    simpa only [Nat.div_add_mod] using each (n/B) (n%B) (Nat.mod_lt n (by omega))
  intro i r hr
  have eq := reached (V:=V) (i:=i) hd hq hr cert.1 live
  have a := cert.2 _ (context i) ⟨r,hr⟩
  change V (L i) r ≤ H ∧ ¬ hit B D F V (frame L i q) r (V (L i) r) ∧
    ∀ v : Fin H, v.val < V (L i) r → hit B D F V (frame L i q) r v.val at a
  rw [index V L hr]
  exact ⟨fun s sm sn e => a.2.1 ((eq _).mpr ⟨s,sm,sn,e⟩),
    fun v hv => (eq v).mp (a.2.2 ⟨v,by omega⟩ hv)⟩

theorem row_period {B p m : Nat} {L : Nat → Nat} (V : Table) (hb : 0<B)
    (per : From L p m) : From (eval B V L) (B*p) (B*m) := by
  intro n hn
  have j : m ≤ n/B := (Nat.le_div_iff_mul_le hb).mpr (by rwa [Nat.mul_comm])
  unfold eval
  rw [Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ hb,per _ j]

/-- Uniform period bound from a finite list of local contexts. -/
theorem family {B D H F V T w a b m h} (hd : D<B) (ha : 0<a) (hb : b≤1)
    (hh : 0<h) (live : ∀ j f, w j f≠0) (per : From w h m)
    (sample : Sample w a b m h T) (cert : Checks B D H F V T)
    {k} (hk : 0<k) :
    IsSG (rule F (B*(k*a+b)-D)) (eval B V (label w k)) ∧
    From (eval B V (label w k)) (B*(k*h)) (B*(k*m)) := by
  have p := Nat.mul_pos hk ha
  exact ⟨certify hd (by omega) (fun _ => live _ _) (sampled hb hh per sample hk) cert,
    row_period _ (by omega) (repeat_labels per hk)⟩

end Delay
