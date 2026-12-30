import Few

/-! Prefix projection for Few. Adapted from the PAIR25 inverse argument.
    The rival displacement is 48. It forces equality of earlier bits. -/
namespace FewCost
open R16 Height13.Few
set_option maxHeartbeats 20000000
set_option maxRecDepth 70000

def Match (g : Nat → Nat) (p : Bits) (N : Nat) :=
  ∀ n, n < N → g n = code p n
def pull (S : Rule) (t : Nat) := 0<t ∧ S (91*t-50)

variable {S : Rule} {g : Nat → Nat} {p : Bits} {N : Nat}

theorem matched (m : Match g p N) {i r : Nat} (hr : r<91) (lo : 91*i+r<N) :
    g (91*i+r)=block (p i) r := (m _ lo).trans (enc_cell (by decide) _ _ hr)

theorem clear (h : SG S g) (m : Match g p N) {s i j r u : Nat}
    (hs : S s) (hr : r<91) (hu : u<91) (e : s+(91*j+u)=91*i+r)
    (lo : 91*i+r<N) : block (p j) u ≠ block (p i) r := by
  have hx := avoids h hs e
  rw [matched m hu (by omega),matched m hr lo] at hx
  exact hx

theorem behind (h : SG S g) (m : Match g p N) {t i : Nat} (ht : 0<t)
    (hs : S (91*t-48)) (lo : 91*(i+t)+36<N) : p (i+t) = p i := by
  have x := clear h m hs (i:=i+t) (j:=i) (r:=36) (u:=84)
    (by decide) (by decide) (by omega) lo
  cases he : p (i+t) <;> cases hj : p i <;> simp_all [block]

theorem reverse_prefix (pos : Pos S) (h : SG S g) (m : Match g p N) :
    ∀ i, i < (N+54)/91 → (p i = true ↔ ¬ Hit (pull S) p i) := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    have lo : 91*i+36 < N := by omega
    constructor
    · rintro a ⟨t,j,⟨ht,hs⟩,e,b⟩
      have x := clear h m hs (i:=i) (j:=j) (r:=36) (u:=86)
        (by decide) (by decide) (by omega) lo
      simp [a,b,block] at x
    · intro no
      cases a : p i with
      | true => rfl
      | false =>
        have big : 5 < g (91*i+36) := by
          rw [matched m (by decide) lo,a]
          decide
        obtain ⟨s,k,hs,e,v⟩ := (h _).2 5 big
        have ps := pos s hs
        have de := coverIdx 91 k
        have hu : k%91<91 := by omega
        generalize k/91=j, k%91=u at de hu
        rw [← de,matched m hu (by omega)] at v
        have options : ∀ x : Bool, ∀ r : Fin 91, block x r.val=5 →
            (r.val=84 ∧ x=false) ∨ (r.val=86 ∧ x=true) ∨
            ∃ a : Fin 37, ∃ b : Fin 91, b.val+36=r.val+a.val ∧
              block false a.val=block x b.val := by decide +kernel
        rcases options (p j) ⟨u,hu⟩ v with ⟨cu,hj⟩|⟨cu,hj⟩|⟨aa,b,idx,same⟩
        · change u=84 at cu
          have earlier : Hit (pull S) p j := by
            apply Classical.byContradiction
            intro bad
            have := (ih j (by omega) (by omega)).mpr bad
            simp [hj] at this
          obtain ⟨b,l,hit,idx,pl⟩ := earlier
          have aux : S (91*(i-j)-48) := by rwa [show 91*(i-j)-48=s by omega]
          have same := behind h m (i:=l) (t:=i-j) (by omega) aux (by omega)
          exact (no ⟨b,l+(i-j),hit,by omega,same.trans pl⟩).elim
        · change u=86 at cu
          apply False.elim
          apply no
          exact ⟨i-j,j,⟨by omega,by rwa [show 91*(i-j)-50=s by omega]⟩,by omega,hj⟩
        · change b.val+36=u+aa.val at idx
          have la := aa.isLt
          have ne := clear h m hs (i:=i) (j:=j) (r:=aa.val) (u:=b.val)
            (by omega) b.isLt (by omega) (by omega)
          rw [a] at ne
          exact (ne same.symm).elim

theorem project (pos : Pos S) (h : SG S g) (m : Match g p N) :
    ∀ i, i < (N+54)/91 → solve (pull S) i = p i :=
  prefix_unique (fun _ z => z.1) (fun i _ => solved (fun _ z => z.1) i)
    (reverse_prefix pos h m)

theorem forward_prefix {q : Bits}
    (e : ∀ i, i < (N+54)/91 → q i = p i) : Match (code q) p N := by
  intro n hn
  unfold code encode
  by_cases h : n/91 < (N+54)/91
  · rw [e _ h]
  · have fixed : ∀ x y : Bool, ∀ r : Fin 36, block x r.val=block y r.val := by decide +kernel
    exact fixed _ _ ⟨n%91,by omega⟩


theorem whole {S : Rule} {p : Bits} (pos : Pos S) (sg : SG S (code p)) :
    Out (pull S) p := by
  intro i
  exact reverse_prefix (N:=91*i+37) pos sg (fun _ _ => rfl) i (by omega)

end FewCost
