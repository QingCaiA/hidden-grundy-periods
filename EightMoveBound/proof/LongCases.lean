import LeftBooks
import RightBooks2
import RightBooks3
import Confirm
namespace Dly
open PureGame Zones
set_option maxHeartbeats 2400000
variable {S : Nat → Prop} {g : Nat → Nat} {a r b : Nat}

theorem equalCase (D : Game S g a r b) (ha : 2≤a) (e : r=a) (f : b=1) :
    Pure g (13*(a+r+b+1)) := by
  apply fromBook D (a-2) 0 diagonalOK <;> simp only [diagonal,ev] <;> omega

theorem westOne (D : Game S g a r b) (hr : 2≤r) (ra : r<a) (e : b=a+r+2) :
    Pure g (13*(a+r+b+1)) := by
  apply fromBook D (r-2) (a-r-1) singleOK <;> simp only [single,ev] <;> omega

theorem westTwo (D : Game S g a r b) (hr : 2≤r) (ra : r<a) (e : b=2*(a+r+1)+1) :
    Pure g (13*(a+r+b+1)) := by
  apply fromBook D (r-2) (a-r-1) doubleBlockOK <;> simp only [doubleBlock,ev] <;> omega

theorem east2 (D : Game S g a r b) (ha : 2≤a) (ar : a<r) (e : b=2*r+2) :
    Pure g (13*(a+r+b+1)) := by
  by_cases h : r=a+1
  · apply fromBook D (a-2) 0 east2AOK <;> simp only [east2A,ev] <;> omega
  by_cases h' : r=a+2
  · apply fromBook D (a-2) 0 east2BOK <;> simp only [east2B,ev] <;> omega
  by_cases l : r+2≤2*a+3
  · apply fromBook D (2*a+3-r-2) (r-a-3) east2COK <;> simp only [east2C,ev] <;> omega
  apply fromBook D (a-2) (r+2-2*a-3) east2DOK <;> simp only [east2D,ev] <;> omega

theorem east3 (D : Game S g a r b) (ha : 3≤a) (ar : a<r) (e : b=2*r+3) :
    Pure g (13*(a+r+b+1)) := by
  by_cases h : r=a+1
  · apply fromBook D (a-3) 0 east3AOK <;> simp only [east3A,ev] <;> omega
  by_cases h' : r=a+2
  · apply fromBook D (a-3) 0 east3BOK <;> simp only [east3B,ev] <;> omega
  by_cases l : r+3≤2*a+3
  · apply fromBook D (2*a+3-r-3) (r-a-3) east3COK <;> simp only [east3C,ev] <;> omega
  apply fromBook D (a-3) (r+3-2*a-3) east3DOK <;> simp only [east3D,ev] <;> omega
end Dly
