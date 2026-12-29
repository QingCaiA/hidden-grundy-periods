import Local
import PureGame.Rigidity
namespace Delay
open PureGame PureGame.Rigidity
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000

def ten := [10,8,5,3,2]
def eleven := [11,8,5,3,2]
namespace Stop10
def w : Schedule := fun j _ => if j=0 then 1 else 2
noncomputable def V : Table := fun x =>
  if x=1 then get [0,0,1,1,2,2,3,0,4,1,3,2,4] else
  if x=2 then get [0,0,1,1,2,2,3,0,4,1,5,2,3] else
  fun _ => 0
def contexts : List Frame :=
  [(1,0,0,0),
   (1,1,0,0),
   (2,1,0,1),
   (2,2,1,1),
   (2,2,1,2),
   (2,2,2,2)]

theorem sample : Sample w 1 1 1 1 contexts := by decide +kernel
theorem check : Checks 13 9 5 ten V contexts := by decide +kernel
theorem live : ∀ j f, w j f ≠ 0 := by
  intro j f
  unfold w
  grind
theorem period : From w 1 1 := by
  intro j hj
  funext f
  unfold w
  grind
noncomputable def g (k : Nat) := eval 13 V (label w k)
theorem mex {k} (hk : 0<k) : IsSG (rule ten (13*(k+1)-9)) (g k) := by
  have e := family (by decide) (by decide) (by decide) (by decide) live period sample check hk
  simpa only [g,Nat.mul_one] using e.1
end Stop10

namespace Stop10
theorem check11 : Checks 13 9 5 eleven V contexts := by decide +kernel
theorem mex11 {k} (hk : 0<k) : IsSG (rule eleven (13*(k+1)-9)) (g k) := by
  have e := family (by decide) (by decide) (by decide) (by decide) live period sample check11 hk
  simpa only [g,Nat.mul_one] using e.1
end Stop10

namespace Flip
def w : Schedule := fun j _ => if j%2=0 then 1 else 2
noncomputable def V : Table := fun x =>
  if x=1 then get [0,0,1,1,2,2,3,0,4,1,3,2,4] else
  if x=2 then get [0,0,1,1,2,2,4,0,3,1,4,2,3] else
  fun _ => 0
def contexts : List Frame :=
  [(1,0,0,0),
   (1,0,0,1),
   (1,1,0,0),
   (1,1,0,1),
   (1,1,2,1),
   (1,1,2,2),
   (1,2,2,1),
   (1,2,2,2),
   (2,1,1,1),
   (2,1,1,2),
   (2,2,1,1),
   (2,2,1,2)]

theorem sample : Sample w 1 0 0 2 contexts := by decide +kernel
theorem check : Checks 13 4 4 ten V contexts := by decide +kernel
theorem live : ∀ j f, w j f ≠ 0 := by
  intro j f
  unfold w
  grind
theorem period : From w 2 0 := by
  intro j hj
  funext f
  unfold w
  grind
noncomputable def g (k : Nat) := eval 13 V (label w k)
theorem mex {k} (hk : 0<k) : IsSG (rule ten (13*(k+0)-4)) (g k) := by
  have e := family (by decide) (by decide) (by decide) (by decide) live period sample check hk
  simpa only [g,Nat.mul_one] using e.1
end Flip

namespace Pulse
def w : Schedule := fun j f => if j=0 then 1 else if j=1 ∧ f=true then 2 else 3
noncomputable def V : Table := fun x =>
  if x=1 then get [0,0,1,1,2,2,3,0,4,1,3,2,4] else
  if x=2 then get [0,0,1,1,2,2,5,0,6,1,3,2,4] else
  if x=3 then get [0,0,1,1,2,2,4,0,5,1,3,2,4] else
  fun _ => 0
def contexts : List Frame :=
  [(1,0,0,0),
   (1,0,0,1),
   (1,1,0,0),
   (1,1,0,1),
   (2,1,1,1),
   (2,1,1,2),
   (3,2,1,1),
   (3,2,1,2),
   (3,2,2,3),
   (3,3,1,1),
   (3,3,1,2),
   (3,3,2,3),
   (3,3,3,3)]

theorem sample : Sample w 1 0 2 1 contexts := by decide +kernel
theorem check : Checks 13 4 6 eleven V contexts := by decide +kernel
theorem live : ∀ j f, w j f ≠ 0 := by
  intro j f
  unfold w
  grind
theorem period : From w 1 2 := by
  intro j hj
  funext f
  unfold w
  grind
noncomputable def g (k : Nat) := eval 13 V (label w k)
theorem mex {k} (hk : 0<k) : IsSG (rule eleven (13*(k+0)-4)) (g k) := by
  have e := family (by decide) (by decide) (by decide) (by decide) live period sample check hk
  simpa only [g,Nat.mul_one] using e.1
end Pulse

end Delay
