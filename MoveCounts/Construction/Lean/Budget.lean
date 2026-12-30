import Pullback
import Counter.Inverse

/-! The first block forces its full nine-move overhead and the image of 1.
    The filter accounting adapts the PAIR25 proof to this new projection. -/
namespace FewCost
open R16 Height13.Few
set_option maxRecDepth 80000
set_option maxHeartbeats 16000000

def size (S : Rule) (k M : Nat) :=
  (∃ a : List Nat, a.length ≤ k ∧ ∀ s, S s ↔ s ∈ a) ∧ ∀ s, S s → s ≤ M

def Src (p : Bits) (L k M : Nat) :=
  ∃ T : Rule, Pos T ∧ T 1 ∧ size T k M ∧ ∀ i, i<L → solve T i=p i
def Dst (p : Bits) (N k M : Nat) :=
  ∃ S : Rule, Pos S ∧ size S k M ∧ ∃ g, SG S g ∧ Match g p N

def wanted (n v : Nat) (a : List Nat) :=
  ∀ s : Fin 91, s.val ≤ n → block true (n-s.val)=v →
    (∀ j : Fin 91, s.val+j.val<91 → block true j.val ≠ block true (s.val+j.val)) →
    s.val ∈ a
instance (n v : Nat) (a : List Nat) : Decidable (wanted n v a) := by
  unfold wanted
  infer_instance

theorem front_forces {S : Rule} {g : Nat → Nat} (h : SG S g)
    (fr : ∀ n, n<91 → g n = block true n) {n v : Nat} {a : List Nat}
    (hn : n<91) (hv : v<block true n) (w : wanted n v a) :
    ∃ s ∈ a, S s := by
  rw [← fr n hn] at hv
  obtain ⟨s,j,ok,e,eq⟩ := (h n).2 v hv
  rw [fr j (by omega)] at eq
  refine ⟨s,w ⟨s,by omega⟩ (by change s≤n;omega) ?_ ?_,ok⟩
  · change block true (n-s)=v
    rwa [show n-s=j by omega]
  · intro r le
    change s+r.val<91 at le
    have ne := avoids h ok (j:=r.val) (i:=s+r.val) rfl
    rw [fr _ r.isLt,fr _ le] at ne
    exact ne

def basis : List Nat := [2,3,5,8,11,17,41,48,74,80]

theorem required {S : Rule} {g : Nat → Nat} (h : SG S g)
    (fr : ∀ n, n<91 → g n = block true n) :
    ∀ s ∈ basis, S s := by
  have claim (n v s : Nat) (hn : n<91) (hv : v<block true n)
      (w : wanted n v [s]) : S s := by
    simpa using front_forces h fr hn hv w
  intro s hs
  simp only [basis,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact claim 2 0 2 (by decide) (by decide +kernel) (by decide +kernel)
  · exact claim 4 0 3 (by decide) (by decide +kernel) (by decide +kernel)
  · exact claim 5 0 5 (by decide) (by decide +kernel) (by decide +kernel)
  · exact claim 8 0 8 (by decide) (by decide +kernel) (by decide +kernel)
  · exact claim 58 4 11 (by decide) (by decide +kernel) (by decide +kernel)
  · exact claim 23 3 17 (by decide) (by decide +kernel) (by decide +kernel)
  · exact claim 51 3 41 (by decide) (by decide +kernel) (by decide +kernel)
  · exact claim 58 3 48 (by decide) (by decide +kernel) (by decide +kernel)
  · exact claim 84 3 74 (by decide) (by decide +kernel) (by decide +kernel)
  · exact claim 90 3 80 (by decide) (by decide +kernel) (by decide +kernel)

theorem pins {p : Bits} {S : Rule} {g : Nat → Nat} {N : Nat}
    (hp : p 0=true) (hn : 91≤N) (h : SG S g) (m : Match g p N) :
    (∀ s ∈ fixed, S s) ∧ pull S 1 := by
  have fr : ∀ n, n<91 → g n = block true n := by
    intro n lt
    have he := matched m (i:=0) (r:=n) lt (by omega)
    simpa [hp] using he
  have a := required h fr
  have sub : ∀ s ∈ fixed, s ∈ basis := by decide +kernel
  exact ⟨fun s hs => a s (sub s hs),by decide,a 41 (by decide)⟩

theorem canonical {p : Bits} {S : Rule} (hp : p 0=true) (pos : Pos S)
    (h : SG S (code p)) :
    Out (pull S) p ∧ pull S 1 ∧ (∀ s, lift (pull S) s → S s) ∧
    SG (lift (pull S)) (code p) := by
  have out := whole pos h
  obtain ⟨base,one⟩ := pins hp (N:=91) (by decide) h (fun _ _ => rfl)
  refine ⟨out,one,?_,Ports.certify certificate (fun _ ht => ht.1) one out⟩
  rintro s (hs|⟨t,ht,x,hx,rfl⟩)
  · exact base s hs
  · have hx' : x=50 := by simpa [offsets] using hx
    rw [hx']
    exact ht.2

def selected (s : Nat) := decide (s%91=41)
noncomputable def getList (a : List Nat) := (a.filter selected).map fun s => (s+50)/91

theorem extracted {a : List Nat} {S : Rule} (e : ∀ s, S s ↔ s ∈ a) (t : Nat) :
    pull S t ↔ t ∈ getList a := by
  simp only [getList,List.mem_map,List.mem_filter,selected,decide_eq_true_eq,← e]
  constructor
  · rintro ⟨h,w⟩
    exact ⟨91*t-50,⟨w,by omega⟩,by omega⟩
  · rintro ⟨s,⟨w,m⟩,rfl⟩
    exact ⟨by omega,by rwa [show 91*((s+50)/91)-50=s by omega]⟩

theorem cost_filter {b : List Nat} (a : List Nat) (nd : b.Nodup)
    (sub : ∀ x ∈ b, x ∈ a ∧ selected x=false) :
    (a.filter selected).length + b.length ≤ a.length := by
  induction b generalizing a with
  | nil => simpa using List.length_filter_le selected a
  | cons y ys ih =>
    obtain ⟨ne,nd'⟩ := List.nodup_cons.mp nd
    obtain ⟨hy,ny⟩ := sub y (by simp)
    have sm := ih (a.erase y) nd' (by
      intro x hx
      have he : x ≠ y := by rintro rfl; exact ne hx
      rw [List.mem_erase_of_ne he]
      exact sub x (by simp [hx]))
    have eq (l : List Nat) : (l.erase y).filter selected = l.filter selected := by
      induction l with
      | nil => rfl
      | cons z zs ihz =>
        by_cases hz : z=y
        · subst z
          simp [ny]
        · simp [hz,ihz,List.filter_cons]
    have nz : 0 < a.length := List.length_pos_of_mem hy
    rw [eq,List.length_erase_of_mem hy] at sm
    rw [List.length_cons]
    omega

theorem reverse_size {S : Rule} {g : Nat → Nat} {p : Bits} {N k M : Nat}
    (hp : p 0=true) (hn : 91≤N) (h : SG S g) (m : Match g p N) (b : size S k M) :
    9≤k ∧ 80≤M ∧ size (pull S) (k-9) ((M+50)/91) := by
  obtain ⟨⟨a,len,e⟩,bd⟩ := b
  obtain ⟨pin,_⟩ := pins hp hn h m
  have s : (a.filter selected).length+9 ≤ a.length := by
    apply cost_filter (b:=fixed) a (by decide)
    intro x hx
    have filt : ∀ x ∈ fixed, selected x=false := by decide +kernel
    exact ⟨(e x).mp (pin x hx),filt _ hx⟩
  refine ⟨by omega,bd 80 (pin 80 (by decide)),⟨getList a,?_,extracted e⟩,?_⟩
  · simp only [getList,List.length_map]
    omega
  · rintro t ⟨pos,hs⟩
    have := bd _ hs
    omega

theorem forward_size {T : Rule} {k M : Nat} (hk : 9≤k) (hm : 80≤M)
    (b : size T (k-9) ((M+50)/91)) : size (lift T) k M := by
  obtain ⟨⟨a,len,e⟩,bd⟩ := b
  refine ⟨⟨fixed ++ a.map (fun t => 91*t-50),?_,?_⟩,?_⟩
  · rw [List.length_append,List.length_map, show fixed.length=9 by decide]
    omega
  · intro s
    simp only [lift,Ports.moves,offsets,List.mem_singleton,exists_eq_left,
      List.mem_append,List.mem_map,← e,eq_comm]
  · rintro s (hs|⟨t,ht,x,hx,rfl⟩)
    · have m : ∀ s ∈ fixed, s≤80 := by decide +kernel
      exact Nat.le_trans (m s hs) hm
    · have := bd t ht
      have : x=50 := by simpa [offsets] using hx
      omega

theorem budget {p : Bits} (hp : p 0=true) {N : Nat} (hn : 91≤N) (k M : Nat) :
    Dst p N k M ↔ 9≤k ∧ 80≤M ∧ Src p ((N+54)/91) (k-9) ((M+50)/91) := by
  constructor
  · rintro ⟨S,pos,b,g,h,m⟩
    obtain ⟨hk,hm,br⟩ := reverse_size hp hn h m b
    exact ⟨hk,hm,pull S,fun _ z => z.1,(pins hp hn h m).2,br,project pos h m⟩
  · rintro ⟨hk,hm,T,pos,one,b,e⟩
    exact ⟨lift T,Ports.valid certificate pos,forward_size hk hm b,code (solve T),
      Ports.certify certificate pos one (solved pos),forward_prefix e⟩

end FewCost
