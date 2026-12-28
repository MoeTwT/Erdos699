module

public import Erdos699.EightNext25Denominator
public import Erdos699.EightNext25Real
public import Erdos699.EightFourLocalScale
import all Erdos699.EightHkPairCut
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# An integer inequality for the levels at 2 and 5

The signed real upper bound and all three valuation estimates are used
on the very same minor supplied by the good-prime rank argument.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Hk.Next25
open Real Nine FourPoint
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 1000000000
set_option Elab.async false

private theorem combine {q : ℚ} {k R B G C P : ℕ} {A : ℤ}
    (hk : 0 < k) (hR : 0 < R) (hq : q ≠ 0)
    (hb : (C:ℤ)+A+G ≤ B)
    (hnum : (B:ℝ)/1000000 * ((k*R:ℕ):ℝ) * ((10000*R:ℕ):ℝ) ≤ log (q.num.natAbs:ℝ))
    (hreal : log |(q:ℝ)| ≤ (A:ℝ)/1000000 * ((k*R:ℕ):ℝ) * ((10000*R:ℕ):ℝ))
    (hden : 1000000000 * log (q.den:ℝ) ≤ (k:ℝ)*R*R * ((P:ℝ) + (G:ℝ)*10000000)) :
    C*10000000 ≤ P := by
  rw [← Local.log_gap hq] at hden
  have hpos : 0 < (k:ℝ)*R*R := by positivity
  have hc := mul_le_mul_of_nonneg_right (Int.cast_le (R:=ℝ) |>.2 hb) hpos.le
  apply (Nat.cast_le (α:=ℝ)).mp
  apply (mul_le_mul_iff_right₀ hpos).mp
  push_cast at hc hnum hreal ⊢
  linarith only [hc,hnum,hreal,hden]

theorem price_lower25 {n : ℕ} {w : Quad} {x y z k H r B G C : ℕ} {A : ℤ}
    (hrank : PairRank x y z 0 k r B) (harch : ArchBound x y z k H r A)
    (hb : (C:ℤ)+A+G ≤ B) (hg : (y+z-k)*1098612289 ≤ G*10000000)
    (hh : 0 < H) (hr : 0 < r) (hs : r*H ≤ 69310000)
    (hk : 0 < k) (hx : k < x) (hz : k < z) (hin : JointSlots.Input n w) :
    C*10000000 ≤ price25 (x+z) (x+y) k H (levels n).a (levels n).c := by
  obtain ⟨R,hR,hl,hu⟩ := Pair.scale_choice hin.large hh hs
  have hR₀ := lt_of_lt_of_le hr hR
  let m : Fin 4 → ℕ := ![x*R,y*R,z*R,0]
  obtain ⟨P,hp⟩ := some_target25 n w m
  obtain ⟨e,hq,hsupp,hnum⟩ := ranked_minor25 hrank hR hR₀ hin hx hz hp
  have hc : target25 n w 0 = 0 := by simp [target25,shifts25]
  have hnat := (by decide : 2 ≤ 14).trans hin.hn14
  have hreal := harch (a:=w.c) (b:=w.a) (c:=target25 n w) (m:=m) e hnat hR hu
    hin.small.2.2.1 hin.small.1 hc rfl rfl rfl rfl rfl rfl hp hq
  have hm : 0 < m 0 := Nat.mul_pos (lt_trans hk hx) hR₀
  have hden := denominator_price25 (x:=x) (y:=y) (z:=z) (m:=m) (col:=e)
    hin hk hR₀ hl hm rfl rfl rfl rfl (by omega) hg hp hq hsupp
  exact combine hk hR₀ hq hb hnum hreal hden

end Erdos699.Peaks.Eight.Hk.Next25
