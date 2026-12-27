module

public import Erdos699.EightHkPrices1340
public import Erdos699.EightFresh23f
public import Erdos699.EightFresh23e
public import Erdos699.EightFresh27d
public import Erdos699.EightHkPolePrices
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Three additional applications of the minor bound

The new determinants have one pole of order zero. Their remaining
orders and the size of the minor all scale with the same integer R.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Hk
open Nine Nine.Combine FourPoint

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 26000000
set_option exponentiation.threshold 1000000000

private theorem arch23f :
    Pair.ArchBound 2298 0 4624 3078 316 16348 4239 34957 Fresh23f.q Fresh23f.r := by
  intro n R hn hR hu D P e ht he
  have hu' : Real.log n < 16348*((R:ℝ)+1) := by simpa only [Nat.cast_ofNat] using hu
  have hb := Fresh23f.minor_log (m:=![2298*R,0*R,4624*R,3078*R]) D P e hn (by omega) hu'
    rfl (by simp) rfl rfl ht he
  simpa only [Nat.cast_ofNat] using hb

theorem price23f {B n : ℕ} {w : Quad}
    (hrank : PairRank 2298 0 4624 3078 316 4239 B)
    (hb : 80557 ≤ B) (hin : JointSlots.Input n w) :
    456000000000 ≤ pairPrice 6922 5376 0 316 16348 (levels n).a (levels n).b (levels n).d := by
  have hne (i : Fin 3) (j : Fin 4) : Fresh23f.q i ≠ Arch.pole j := by
    fin_cases i <;> fin_cases j <;> norm_num [Fresh23f.q,Arch.pole]
  have hside (i : Fin 3) (hi : i ≠ 2) (j : Fin 4) :
      Vertical.side (Fresh23f.q i-Arch.pole j) =
        Vertical.side (Arch.q (![(0:Fin 3),2,0] i)-Arch.pole j) := by
    fin_cases i <;> fin_cases j <;>
      first | exact (hi rfl).elim | norm_num [Vertical.side,Fresh23f.q,Arch.q,Arch.pole]
  have hp := Pair.price_lower (n:=n) (w:=w) (t:=2) (C₀:=45600) (A:=34957) (B:=B)
    (m₀:=2298) (m₁:=0) (m₂:=4624) (m₃:=3078) (k:=316) (h:=16348) (r:=4239)
    (q:=Fresh23f.q) (ρ:=Fresh23f.r) hrank arch23f hb (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
    Fresh23f.line_r_pos hne hside hin
  norm_num at hp
  exact hp

private theorem arch23e :
    Pair.ArchBound 2195 0 4221 3584 530 15989 4334 23857 Fresh23e.q Fresh23e.r := by
  intro n R hn hR hu D P e ht he
  have hu' : Real.log n < 15989*((R:ℝ)+1) := by simpa only [Nat.cast_ofNat] using hu
  have hb := Fresh23e.minor_log (m:=![2195*R,0*R,4221*R,3584*R]) D P e hn (by omega) hu'
    rfl (by simp) rfl rfl ht he
  simpa only [Nat.cast_ofNat] using hb

theorem price23e {B n : ℕ} {w : Quad}
    (hrank : PairRank 2195 0 4221 3584 530 4334 B)
    (hb : 90357 ≤ B) (hin : JointSlots.Input n w) :
    665000000000 ≤ pairPrice 6416 5779 0 530 15989 (levels n).a (levels n).b (levels n).d := by
  have hne (i : Fin 3) (j : Fin 4) : Fresh23e.q i ≠ Arch.pole j := by
    fin_cases i <;> fin_cases j <;> norm_num [Fresh23e.q,Arch.pole]
  have hside (i : Fin 3) (hi : i ≠ 2) (j : Fin 4) :
      Vertical.side (Fresh23e.q i-Arch.pole j) =
        Vertical.side (Arch.q (![(0:Fin 3),2,0] i)-Arch.pole j) := by
    fin_cases i <;> fin_cases j <;>
      first | exact (hi rfl).elim | norm_num [Vertical.side,Fresh23e.q,Arch.q,Arch.pole]
  have hp := Pair.price_lower (n:=n) (w:=w) (t:=2) (C₀:=66500) (A:=23857) (B:=B)
    (m₀:=2195) (m₁:=0) (m₂:=4221) (m₃:=3584) (k:=530) (h:=15989) (r:=4334)
    (q:=Fresh23e.q) (ρ:=Fresh23e.r) hrank arch23e hb (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
    Fresh23e.line_r_pos hne hside hin
  norm_num at hp
  exact hp

private theorem arch27d :
    Pair.ArchBound 2225 3686 4089 0 495 15172 4568 50000 Fresh27d.q Fresh27d.r := by
  intro n R hn hR hu D P e ht he
  have hu' : Real.log n < 15172*((R:ℝ)+1) := by simpa only [Nat.cast_ofNat] using hu
  have hb := Fresh27d.minor_log (m:=![2225*R,3686*R,4089*R,0*R]) D P e hn (by omega) hu'
    rfl rfl rfl (by simp) ht he
  simpa only [Nat.cast_ofNat] using hb

theorem price27d {B n : ℕ} {w : Quad}
    (hrank : PairRank 2225 3686 4089 0 495 4568 B)
    (hb : 107100 ≤ B) (hin : JointSlots.Input n w) :
    571000000000 ≤ pairPrice 6314 0 5911 495 15172 (levels n).a (levels n).b (levels n).d := by
  have hne (i : Fin 3) (j : Fin 4) : Fresh27d.q i ≠ Arch.pole j := by
    fin_cases i <;> fin_cases j <;> norm_num [Fresh27d.q,Arch.pole]
  have hside (i : Fin 3) (hi : i ≠ 2) (j : Fin 4) :
      Vertical.side (Fresh27d.q i-Arch.pole j) =
        Vertical.side (Arch.q (![(0:Fin 3),1,0] i)-Arch.pole j) := by
    fin_cases i <;> fin_cases j <;>
      first | exact (hi rfl).elim | norm_num [Vertical.side,Fresh27d.q,Arch.q,Arch.pole]
  have hp := Pair.price_lower (n:=n) (w:=w) (t:=1) (C₀:=57100) (A:=50000) (B:=B)
    (m₀:=2225) (m₁:=3686) (m₂:=4089) (m₃:=0) (k:=495) (h:=15172) (r:=4568)
    (q:=Fresh27d.q) (ρ:=Fresh27d.r) hrank arch27d hb (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
    Fresh27d.line_r_pos hne hside hin
  norm_num at hp
  exact hp

end Erdos699.Peaks.Eight.Hk
