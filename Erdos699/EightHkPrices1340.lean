module

public import Erdos699.EightHkPairCut
public import Erdos699.EightFresh23b
public import Erdos699.EightFresh27a
public import Erdos699.EightFresh27b
public import Erdos699.EightFresh27c

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Four applications of the three-pole bounds

The bounds take the numerator estimate as an explicit hypothesis.
The cap on the real absolute value is proved for the same minor.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord1340
open Nine Nine.Combine Hk FourPoint
set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 22000000
set_option exponentiation.threshold 1000000000

private theorem arch23b :
    Pair.ArchBound 1997 0 3955 4048 171 17687 3918 123823 Fresh23b.q Fresh23b.r := by
  intro n R hn hR hu D P e ht he
  have hu' : Real.log n < 17687*((R:ℝ)+1) := by simpa only [Nat.cast_ofNat] using hu
  have hb := Fresh23b.minor_log (m:=![1997*R,0*R,3955*R,4048*R]) D P e hn (by omega) hu'
    rfl (by simp) rfl rfl ht he
  simpa only [Nat.cast_ofNat] using hb

theorem price23b {B n : ℕ} {w : Quad}
    (hrank : PairRank 1997 0 3955 4048 171 3918 B)
    (hb : 148925 ≤ B) (hin : JointSlots.Input n w) :
    251020000000 ≤ pairPrice 5952 6045 0 171 17687 (levels n).a (levels n).b (levels n).d := by
  have hne (i : Fin 3) (j : Fin 4) : Fresh23b.q i ≠ Arch.pole j := by
    fin_cases i <;> fin_cases j <;> norm_num [Fresh23b.q,Arch.pole]
  have hside (i : Fin 3) (hi : i ≠ 2) (j : Fin 4) :
      Vertical.side (Fresh23b.q i-Arch.pole j) =
        Vertical.side (Arch.q (![(0:Fin 3),2,0] i)-Arch.pole j) := by
    fin_cases i <;> fin_cases j <;>
      first | exact (hi rfl).elim | norm_num [Vertical.side,Fresh23b.q,Arch.q,Arch.pole]
  have hp := Pair.price_lower (n:=n) (w:=w) (t:=2) (C₀:=25102) (A:=123823) (B:=B)
    (m₀:=1997) (m₁:=0) (m₂:=3955) (m₃:=4048) (k:=171) (h:=17687) (r:=3918)
    (q:=Fresh23b.q) (ρ:=Fresh23b.r) hrank arch23b hb (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
    Fresh23b.line_r_pos hne hside hin
  norm_num at hp
  exact hp

private theorem arch27a :
    Pair.ArchBound 2345 4676 2979 0 288 15075 4597 40015 Fresh27a.q Fresh27a.r := by
  intro n R hn hR hu D P e ht he
  have hu' : Real.log n < 15075*((R:ℝ)+1) := by simpa only [Nat.cast_ofNat] using hu
  have hb := Fresh27a.minor_log (m:=![2345*R,4676*R,2979*R,0*R]) D P e hn (by omega) hu'
    rfl rfl rfl (by simp) ht he
  simpa only [Nat.cast_ofNat] using hb

theorem price27a {B n : ℕ} {w : Quad}
    (hrank : PairRank 2345 4676 2979 0 288 4597 B)
    (hb : 81078 ≤ B) (hin : JointSlots.Input n w) :
    410630000000 ≤ pairPrice 5324 0 7021 288 15075 (levels n).a (levels n).b (levels n).d := by
  have hne (i : Fin 3) (j : Fin 4) : Fresh27a.q i ≠ Arch.pole j := by
    fin_cases i <;> fin_cases j <;> norm_num [Fresh27a.q,Arch.pole]
  have hside (i : Fin 3) (hi : i ≠ 2) (j : Fin 4) :
      Vertical.side (Fresh27a.q i-Arch.pole j) =
        Vertical.side (Arch.q (![(0:Fin 3),1,0] i)-Arch.pole j) := by
    fin_cases i <;> fin_cases j <;>
      first | exact (hi rfl).elim | norm_num [Vertical.side,Fresh27a.q,Arch.q,Arch.pole]
  have hp := Pair.price_lower (n:=n) (w:=w) (t:=1) (C₀:=41063) (A:=40015) (B:=B)
    (m₀:=2345) (m₁:=4676) (m₂:=2979) (m₃:=0) (k:=288) (h:=15075) (r:=4597)
    (q:=Fresh27a.q) (ρ:=Fresh27a.r) hrank arch27a hb (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
    Fresh27a.line_r_pos hne hside hin
  norm_num at hp
  exact hp

private theorem arch27b :
    Pair.ArchBound 2250 4108 3642 0 564 14808 4680 32916 Fresh27b.q Fresh27b.r := by
  intro n R hn hR hu D P e ht he
  have hu' : Real.log n < 14808*((R:ℝ)+1) := by simpa only [Nat.cast_ofNat] using hu
  have hb := Fresh27b.minor_log (m:=![2250*R,4108*R,3642*R,0*R]) D P e hn (by omega) hu'
    rfl rfl rfl (by simp) ht he
  simpa only [Nat.cast_ofNat] using hb

theorem price27b {B n : ℕ} {w : Quad}
    (hrank : PairRank 2250 4108 3642 0 564 4680 B)
    (hb : 97431 ≤ B) (hin : JointSlots.Input n w) :
    645150000000 ≤ pairPrice 5892 0 6358 564 14808 (levels n).a (levels n).b (levels n).d := by
  have hne (i : Fin 3) (j : Fin 4) : Fresh27b.q i ≠ Arch.pole j := by
    fin_cases i <;> fin_cases j <;> norm_num [Fresh27b.q,Arch.pole]
  have hside (i : Fin 3) (hi : i ≠ 2) (j : Fin 4) :
      Vertical.side (Fresh27b.q i-Arch.pole j) =
        Vertical.side (Arch.q (![(0:Fin 3),1,0] i)-Arch.pole j) := by
    fin_cases i <;> fin_cases j <;>
      first | exact (hi rfl).elim | norm_num [Vertical.side,Fresh27b.q,Arch.q,Arch.pole]
  have hp := Pair.price_lower (n:=n) (w:=w) (t:=1) (C₀:=64515) (A:=32916) (B:=B)
    (m₀:=2250) (m₁:=4108) (m₂:=3642) (m₃:=0) (k:=564) (h:=14808) (r:=4680)
    (q:=Fresh27b.q) (ρ:=Fresh27b.r) hrank arch27b hb (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
    Fresh27b.line_r_pos hne hside hin
  norm_num at hp
  exact hp

private theorem arch27c :
    Pair.ArchBound 2277 4565 3158 0 177 15424 4493 65331 Fresh27c.q Fresh27c.r := by
  intro n R hn hR hu D P e ht he
  have hu' : Real.log n < 15424*((R:ℝ)+1) := by simpa only [Nat.cast_ofNat] using hu
  have hb := Fresh27c.minor_log (m:=![2277*R,4565*R,3158*R,0*R]) D P e hn (by omega) hu'
    rfl rfl rfl (by simp) ht he
  simpa only [Nat.cast_ofNat] using hb

theorem price27c {B n : ℕ} {w : Quad}
    (hrank : PairRank 2277 4565 3158 0 177 4493 B)
    (hb : 91388 ≤ B) (hin : JointSlots.Input n w) :
    260570000000 ≤ pairPrice 5435 0 6842 177 15424 (levels n).a (levels n).b (levels n).d := by
  have hne (i : Fin 3) (j : Fin 4) : Fresh27c.q i ≠ Arch.pole j := by
    fin_cases i <;> fin_cases j <;> norm_num [Fresh27c.q,Arch.pole]
  have hside (i : Fin 3) (hi : i ≠ 2) (j : Fin 4) :
      Vertical.side (Fresh27c.q i-Arch.pole j) =
        Vertical.side (Arch.q (![(0:Fin 3),1,0] i)-Arch.pole j) := by
    fin_cases i <;> fin_cases j <;>
      first | exact (hi rfl).elim | norm_num [Vertical.side,Fresh27c.q,Arch.q,Arch.pole]
  have hp := Pair.price_lower (n:=n) (w:=w) (t:=1) (C₀:=26057) (A:=65331) (B:=B)
    (m₀:=2277) (m₁:=4565) (m₂:=3158) (m₃:=0) (k:=177) (h:=15424) (r:=4493)
    (q:=Fresh27c.q) (ρ:=Fresh27c.r) hrank arch27c hb (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
    Fresh27c.line_r_pos hne hside hin
  norm_num at hp
  exact hp


end Erdos699.Peaks.Eight.Ord1340
