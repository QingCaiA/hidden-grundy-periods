import Wall

namespace Seven
open PureGame PureGame.Rigidity Delay Height13

def Nine (S : Nat → Prop) (a : Nat) :=
  0<a ∧ S (13*a-4) ∧ ∀ t, S t → t%13=9 → 13*a-4≤t

def Thin (S : Nat → Prop) :=
  ∀ u v, S u → S v → u≠2 → v≠2 →
    (u%13=2 ∨ u%13=4) → (v%13=2 ∨ v%13=4) → u=v

theorem pick {S : Nat → Prop} (ex : ∃ s, S s ∧ s%13=9) : ∃ a, Nine S a := by
  obtain ⟨s,ss,ms⟩ := ex
  induction s using Nat.strongRecOn with
  | ind s ih =>
    by_cases h : ∃ t, S t ∧ t%13=9 ∧ t<s
    · obtain ⟨t,st,mt,lt⟩ := h
      exact ih t lt st mt
    refine ⟨s/13+1,by omega,by rwa [show 13*(s/13+1)-4=s by omega],?_⟩
    intro t st mt
    have : ¬ t<s := fun e => h ⟨t,st,mt,e⟩
    omega

theorem budget {L F : List Nat} {a}
    (small : L.length≤7) (ha : Nine (Delay.mem L) a)
    (sub : ∀ x ∈ F, Delay.mem L x) (which : F=ten ∨ F=eleven)
    {u v} (su : Delay.mem L u) (sv : Delay.mem L v)
    (nu : u ∉ F) (nv : v ∉ F) (du : u≠13*a-4) (dv : v≠13*a-4) : u=v := by
  have pos := ha.1
  by_cases e : u=v
  · exact e
  have nd : (u::v::(13*a-4)::F).Nodup := by
    simp only [List.nodup_cons,List.mem_cons]
    refine ⟨fun k => k.elim e (fun l => l.elim du nu),fun k => k.elim dv nv,?_,?_⟩
    · rcases which with rfl|rfl <;> simp [ten,eleven] <;> omega
    rcases which with rfl|rfl <;> decide
  have inc : u::v::(13*a-4)::F ⊆ L := by
    intro x h
    simp only [List.mem_cons] at h
    rcases h with rfl|rfl|rfl|h
    · exact su
    · exact sv
    · exact ha.2.1
    exact sub x h
  have t := nd.length_le_of_subset inc
  have len : F.length=5 := by rcases which with rfl|rfl <;> rfl
  simp only [List.length_cons,len] at t
  omega

theorem before {S g a} (B : Board S g) (ha : Nine S a) {i} (lt : i<a) :
    g (13*i+6)=3 ∧ g (13*i+8)=4 ∧ g (13*i+10)≠4 :=
  B.entry i (fun s ss m => by have := ha.2.2 s ss m;omega)

theorem forbidLeft {S g a b j d} (B : Board S g) (ha : Nine S a) (thin : Thin S)
    (sb : S (13*b-2)) (hb : 0<b) (hd : 0<d) (le : d≤a) (e : d+j=b)
    (c : g (13*j+8)=4) (f : g (13*j+10)=3) : False := by
  obtain ⟨i,h⟩ := B.wrap d
  have front := before B ha (i:=a-d) (by omega)
  exact B.obstruction i thin
    (fun w => h _ 10 (13*(a-d)+6) ha.2.1 (by omega) (w.trans front.1.symm))
    (fun w => h _ 10 (13*j+8) sb (by omega) (w.trans c.symm))
    (fun w => h _ 12 (13*j+10) sb (by omega) (w.trans f.symm))
    (fun w => h _ 12 (13*(a-d)+8) ha.2.1 (by omega) (w.trans front.2.1.symm))

theorem forceTen {L : List Nat} {g a A} (B : Board (Delay.mem L) g)
    (ch : A ∈ choices7) (pr : Prefix (Delay.mem L) A) (ha : Nine (Delay.mem L) a)
    (small : L.length≤7) (h8 : g 8=4) (h10 : g 10=3) :
    Thin (Delay.mem L) ∧ (∀ x ∈ ten, Delay.mem L x) ∧ ¬Delay.mem L 11 := by
  have spec : (∀ x ∈ ten, Delay.mem L x) ∨ (∀ x ∈ eleven, Delay.mem L x) := by
    have h : (∀ x ∈ ten, x<13 ∧ x∈A) ∨ (∀ x ∈ eleven, x<13 ∧ x∈A) :=
      (show ∀ A ∈ choices7, (∀ x ∈ ten, x<13 ∧ x∈A) ∨
        (∀ x ∈ eleven, x<13 ∧ x∈A) by decide +kernel) A ch
    exact h.imp (fun t x m => (pr x (t x m).1).mpr (t x m).2)
      (fun t x m => (pr x (t x m).1).mpr (t x m).2)
  have pos := ha.1
  have thin : Thin (Delay.mem L) := by
    intro u v su sv nu nv ru rv
    rcases spec with t|t
    · apply budget small ha t (.inl rfl) su sv
      all_goals first | omega | (simp [ten];omega)
    apply budget small ha t (.inr rfl) su sv
    all_goals first | omega | (simp [eleven];omega)
  have no : ¬Delay.mem L 11 := fun s =>
    forbidLeft (b:=1) (d:=1) (j:=0) B ha thin s (by decide) (by decide) pos rfl h8 h10
  refine ⟨thin,?_,no⟩
  exact spec.elim id (fun t => False.elim (no (t 11 (by decide))))

theorem pair {L : List Nat} {g p M a A t} (B : Board (Delay.mem L) g)
    (ch : A ∈ choices7) (pr : Prefix (Delay.mem L) A) (ha : Nine (Delay.mem L) a)
    (small : L.length≤7) (sub : ∀ x ∈ ten, Delay.mem L x)
    (least : Least g p) (bound : ∀ s, Delay.mem L s → s≤M)
    (st : Delay.mem L t) (mt : t%13=4) : p≤2*M := by
  have pos := ha.1
  let q := 13*a-4+t
  have qpos : 0<q := by unfold q;omega
  have mod : q%13=0 := by unfold q;omega
  have side : Covered (Delay.mem L) q 9 ∧ Covered (Delay.mem L) q 11 := by
    constructor
    · intro s ss m
      refine ⟨t,st,.inl ?_⟩
      by_cases h : s=13*a-4
      · rw [h]
      have e := budget small ha sub (.inl rfl) ss st (by simp [ten];omega)
        (by simp [ten];omega) h (by omega)
      omega
    intro s ss m
    have e := budget small ha sub (.inl rfl) ss st (by simp [ten];omega)
      (by simp [ten];omega) (by omega) (by omega)
    omega
  obtain ⟨pp,N,rep⟩ := least.1
  have h := paired7 B.pos B.mex pp (a:=N) rep bound ch pr B.safe qpos mod (.inl side)
  have := least.2 q ⟨qpos,N,h⟩
  have := bound _ ha.2.1
  have := bound _ st
  unfold q at *
  omega

end Seven
