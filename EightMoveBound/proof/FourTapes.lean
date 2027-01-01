import Zones
namespace Zones
noncomputable section
set_option maxHeartbeats 2000000

structure Book where
  a : Cut
  r : Cut
  b : Cut
  q : Cut
  x : Tape
  y : Tape
  z : Tape
  w : Tape

def Book.ok (c : Book) :=
  valid c.q c.x (shift c.a c.z ++ shift one c.y) &&
  valid c.q c.y (c.x ++ shift c.a c.w ++ shift one c.z ++ shift c.b c.x) &&
  valid c.q c.z (c.y ++ shift one c.w ++ shift c.r c.x ++ shift c.b c.y) &&
  valid c.q c.w (c.z ++ shift c.r c.y ++ shift c.b c.z)

abbrev Label := Nat → Nat → Prop
def lag (d : Nat) (s : Label) : Label := fun i k => d≤i ∧ s (i-d) k
def join (p q : Label) : Label := fun i k => p i k ∨ q i k

structure Model (a r b n : Nat) (x y z w : Label) : Prop where
  X : Law n x (join (lag a z) (lag 1 y))
  Y : Law n y (join (join (join x (lag a w)) (lag 1 z)) (lag b x))
  Z : Law n z (join (join (join y (lag 1 w)) (lag r x)) (lag b y))
  W : Law n w (join (join z (lag r y)) (lag b z))

theorem joined (u v : Nat) (s t : Tape) :
    Has u v (s++t) = join (Has u v s) (Has u v t) := by
  funext i k;exact propext cat
theorem shifted (u v : Nat) (d : Cut) (s : Tape) :
    Has u v (shift d s) = lag (ev u v d) (Has u v s) := by
  funext i k;exact propext slide
theorem model (u v : Nat) {c : Book} (ok : c.ok = true) :
    Model (ev u v c.a) (ev u v c.r) (ev u v c.b) (ev u v c.q)
      (Has u v c.x) (Has u v c.y) (Has u v c.z) (Has u v c.w) := by
  simp only [Book.ok,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨h,j⟩,k⟩,l⟩ := ok
  have e : ev u v one=1 := by simp [ev,one]
  constructor
  · simpa only [joined,shifted,e] using verified u v h
  · simpa only [joined,shifted,e] using verified u v j
  · simpa only [joined,shifted,e] using verified u v k
  · simpa only [joined,shifted,e] using verified u v l

theorem both (n : Nat) (s t : Label) :
    twice n (join s t) = join (twice n s) (twice n t) := by
  funext i k;apply propext
  simp only [twice,join,and_or_left,or_assoc,or_left_comm,or_comm]
theorem move (n d : Nat) (s : Label) : twice n (lag d s) = lag d (twice n s) := by
  funext i k;apply propext
  simp only [twice,lag,Nat.sub_sub]
  rw [Nat.add_comm n d]
  by_cases a : d≤i
  · by_cases b : n+d≤i
    · simp [a,show n≤i by omega,show d≤i-n by omega,show n≤i-d by omega]
    simp [a,show ¬ n≤i-d by omega]
    intro hi hd
    omega
  simp [a,show ¬d≤i-n by omega]

theorem present {p t : Label} {n i : Nat} (h : Law n p t) (l : i<n+n) :
    ∃ k, twice n p i k := by
  by_cases lt : i<n
  · obtain ⟨k,e⟩ := h.1 i lt
    exact ⟨k,.inl e⟩
  obtain ⟨k,e⟩ := h.1 (i-n) (by omega)
  exact ⟨k,.inr ⟨by omega,e⟩⟩
end
end Zones
