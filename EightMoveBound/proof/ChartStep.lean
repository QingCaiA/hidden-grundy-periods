import Charts
namespace ZSix.Chart
set_option maxHeartbeats 3800000
variable {a r b : Nat} (C : Chart a r b)
def X3 (i) := C.m i<a
def X4 (i) := a<C.m i
def Y3 (i) := a≤C.m i ∧ C.m i+C.t i<a+r
def Y4 (i) := C.m i<a ∧ (0<C.m i ∨ i=0)
def Z3 (i) := C.m i+C.t i<r
def Z4 (i) := a≤C.m i
def W3 (i) := r≤C.m i+C.t i ∧ C.m i+C.t i<a+r
def W4 (i) := C.m i+C.t i<r

theorem stepX3 (pr : 0<r) (ra : r<a) (i : Nat) : C.X3 i ↔
    ¬((a≤i ∧ C.Z3 (i-a)) ∨ (1≤i ∧ C.Y3 (i-1))) := by
  have li := C.range i
  have si := C.lastBlock i
  have la := C.range (i-a)
  have pa := C.near i a (by omega)
  have l1 := C.range (i-1)
  have p1 := C.near i 1 (by omega)
  unfold X3 Z3 Y3
  omega

theorem stepY3 (pr : 0<r) (ra : r<a) (i : Nat) : C.Y3 i ↔
    ¬(C.X3 i ∨ (a≤i ∧ C.W3 (i-a)) ∨ (1≤i ∧ C.Z3 (i-1))) := by
  have li := C.range i
  have si := C.lastBlock i
  have la := C.range (i-a)
  have pa := C.near i a (by omega)
  have l1 := C.range (i-1)
  have p1 := C.near i 1 (by omega)
  unfold Y3 X3 W3 Z3
  omega

theorem stepZ3 (pr : 0<r) (ra : r<a) (i : Nat) : C.Z3 i ↔
    ¬(C.Y3 i ∨ (1≤i ∧ C.W3 (i-1)) ∨ (r≤i ∧ C.X3 (i-r)) ∨ (b≤i ∧ C.X3 (i-b))) := by
  have li := C.range i
  have si := C.lastBlock i
  have l1 := C.range (i-1)
  have p1 := C.near i 1 (by omega)
  have lr := C.range (i-r)
  have pr := C.near i r (by omega)
  have lb := C.range (i-b)
  have pb := C.far i
  unfold Z3 Y3 W3 X3
  omega

theorem stepW3 (pr : 0<r) (ra : r<a) (i : Nat) : C.W3 i ↔
    ¬(C.Z3 i ∨ (r≤i ∧ C.Y3 (i-r)) ∨ (b≤i ∧ C.Y3 (i-b))) := by
  have li := C.range i
  have si := C.lastBlock i
  have lr := C.range (i-r)
  have pr := C.near i r (by omega)
  have lb := C.range (i-b)
  have pb := C.far i
  unfold W3 Z3 Y3
  omega

theorem stepX4 (pr : 0<r) (ra : r<a) (i : Nat) : C.X4 i ↔
    ¬C.X3 i ∧ ¬((a≤i ∧ C.Z4 (i-a)) ∨ (1≤i ∧ C.Y4 (i-1))) := by
  have li := C.range i
  have si := C.lastBlock i
  have la := C.range (i-a)
  have pa := C.near i a (by omega)
  have l1 := C.range (i-1)
  have p1 := C.near i 1 (by omega)
  unfold X4 X3 Z4 Y4
  omega

theorem stepY4 (pr : 0<r) (ra : r<a) (i : Nat) : C.Y4 i ↔
    ¬C.Y3 i ∧ ¬(C.X4 i ∨ (a≤i ∧ C.W4 (i-a)) ∨ (1≤i ∧ C.Z4 (i-1))) := by
  have li := C.range i
  have si := C.lastBlock i
  have la := C.range (i-a)
  have pa := C.near i a (by omega)
  have l1 := C.range (i-1)
  have p1 := C.near i 1 (by omega)
  unfold Y4 Y3 X4 W4 Z4
  omega

theorem stepZ4 (pr : 0<r) (ra : r<a) (i : Nat) : C.Z4 i ↔
    ¬C.Z3 i ∧ ¬(C.Y4 i ∨ (1≤i ∧ C.W4 (i-1)) ∨ (r≤i ∧ C.X4 (i-r)) ∨ (b≤i ∧ C.X4 (i-b))) := by
  have li := C.range i
  have si := C.lastBlock i
  have l1 := C.range (i-1)
  have p1 := C.near i 1 (by omega)
  have lr := C.range (i-r)
  have pr := C.near i r (by omega)
  have lb := C.range (i-b)
  have pb := C.far i
  unfold Z4 Z3 Y4 W4 X4
  omega

theorem stepW4 (pr : 0<r) (ra : r<a) (i : Nat) : C.W4 i ↔
    ¬C.W3 i ∧ ¬(C.Z4 i ∨ (r≤i ∧ C.Y4 (i-r)) ∨ (b≤i ∧ C.Y4 (i-b))) := by
  have li := C.range i
  have si := C.lastBlock i
  have lr := C.range (i-r)
  have pr := C.near i r (by omega)
  have lb := C.range (i-b)
  have pb := C.far i
  unfold W4 W3 Z4 Y4
  omega

end ZSix.Chart
