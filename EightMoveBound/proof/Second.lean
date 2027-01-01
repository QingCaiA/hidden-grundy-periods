import Front
namespace ZSix
open PureGame PureGame.Rigidity Delay Seven Oct
set_option maxHeartbeats 1800000
variable {S : Nat → Prop} {g : Nat → Nat} {a b r i j d : Nat}

def Band (g : Nat → Nat) (a b : Nat) := ∀ i, i<b → b≤i+a → X g i=4

namespace PlusTwo
variable (D : PlusTwo S g a r b (13*b-2))
include D

theorem guard (hi : i<b) (low : b≤i+a) (on : b≤i+r) (z : Z g i=3) :
    W g (i+r-b)=3 := by
  have pa := D.ha.1;have ab := D.hb
  obtain ⟨k,h⟩ := D.wrap (b-i)
  have st := before D.toBoard D.ha (i:=a-(b-i)) (by omega)
  have z3 : Z g k≠3 := fun l => h _ 10 (13*(a-(b-i))+6) D.ha.2.1 (by omega) (l.trans st.1.symm)
  have w4 : W g k≠4 := fun l => h _ 12 (13*(a-(b-i))+8) D.ha.2.1 (by omega) (l.trans st.2.1.symm)
  have w3 : W g k≠3 := fun l => h _ 12 (13*i+10) D.sv (by omega) (l.trans z.symm)
  have := D.line k
  have t := D.getW (i:=k) (Nat.le_refl 3) (by omega)
  have u := D.getW (i:=k) (k:=4) (by decide) (by omega)
  have zk : Z g k=4 := by omega
  have ne : W g (i+r-b)≠4 := fun l => h _ 10 (13*(i+r-b)+12) D.su (by omega) (zk.trans l.symm)
  have := D.earlyWord (i:=i+r-b) (by omega)
  have := bits a (i+r-b)
  omega

theorem last (band : Band g a b) (hi : i<b) (low : b≤i+a) :
    Z g (i+r)≠3 ∧ W g (i+r)≠4 := by
  have pa := D.ha.1;have ab := D.hb
  have x := band i hi low
  have e := D.right D.su (i:=i) rfl
  have t := D.line i
  have t' := D.line (i+r)
  by_cases z : Z g i=4
  · have y := D.together hi x (by omega)
    omega
  have z3 : Z g i=3 := (D.zcap hi).resolve_right z
  have eq : Z g (i+r)=4 := by
    by_cases on : b≤i+r
    · have w := D.guard hi low on z3
      have k := D.left D.sv (by omega) (i:=i+r-b) (j:=i+r) (by omega)
      by_cases l : Z g (i+r)≤4
      · omega
      have src := D.getZ (i:=i+r) (k:=4) (by decide) (by omega)
      rw [Nat.add_sub_cancel] at src
      omega
    have xi := band (i+r) (by omega) (by omega)
    obtain ⟨_,m⟩ := D.forced (by omega) xi
    have := D.line (i+r-a)
    have y : Y g (i+r)=3 := by
      by_cases l : Y g (i+r)=3
      · exact l
      have src := D.getY (i:=i+r) (Nat.le_refl 3) (by omega)
      rw [Nat.add_sub_cancel] at src
      omega
    have := D.zcap (i:=i+r) (by omega)
    omega
  omega

end PlusTwo

theorem second (D : PlusTwo S g a r b (13*b-2)) (band : Band g a b) :
    Pure g (13*(b+r)) := by
  have pa := D.ha.1;have ab := D.hb
  apply sumClose D.toField D.ha D.ps (by omega) (by omega) (by omega) ab
  intro i l h
  have k := D.last band (i:=i-r) (by omega) (by omega)
  rwa [Nat.sub_add_cancel (by omega : r≤i)] at k
end ZSix
