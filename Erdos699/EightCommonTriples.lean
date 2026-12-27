module

public import Erdos699.EightCommonPeaks
public import Erdos699.NineCombine
public import Erdos699.EightCarry24_19_27

/-!
# Additional bounds from the powers of 2, 3 and 7

The relation 81 = 32 + 49 gives these three-coordinate bounds at
all positions. The common divisor estimates are checked separately.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.CommonTriples
open Nine

set_option exponentiation.threshold 1000000000
set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

private def u261 : Three.Data :=
  Gain.make 144 114 162 168171 170041 5795693555572065553088512 2076 48168 102131 2295574 621386 934486 746464

private theorem u261_ok : u261.gained 5795693555572065553088512 1000000 100000000 := by decide +kernel

private theorem u261_common : u261.commonGain 5795693555572065553088512 := by
  intro k s hk hs
  exact NewCarry.f24_19_27 ((show 47049 ≤ u261.t by decide +kernel).trans hk) hs _ _ _

def cut261 : Combine.Row := ⟨⟨1,1,0,1⟩, ⟨621386,934486,0,746464⟩, 2295574⟩

theorem bound261 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut261.holds (levels n) := by
  have h : min (low 9 1000000 n 2) 621386 + min (low 9 1000000 n 3) 934486 +
      min (low 9 1000000 n 7) 746464 < 2295574 :=
    Grid.triple hn ((show 9 ≤ 14 by decide).trans hn14) u261 rfl rfl rfl
      (by decide +kernel) u261_ok u261_common
  simpa only [Combine.Row.holds, Combine.Row.value, cut261, levels, Quad.pack, one_mul,
    zero_mul, min_self, Nat.add_zero] using h

private def u265 : Three.Data :=
  Gain.make 144 114 162 168171 170041 5795693555572065553088512 2080 48075 102406 2293083 620191 932689 745028

private theorem u265_ok : u265.gained 5795693555572065553088512 1000000 100000000 := by decide +kernel

private theorem u265_common : u265.commonGain 5795693555572065553088512 := by
  intro k s hk hs
  exact NewCarry.f24_19_27 ((show 47049 ≤ u265.t by decide +kernel).trans hk) hs _ _ _

def cut265 : Combine.Row := ⟨⟨1,1,0,1⟩, ⟨620191,932689,0,745028⟩, 2293083⟩

theorem bound265 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut265.holds (levels n) := by
  have h : min (low 9 1000000 n 2) 620191 + min (low 9 1000000 n 3) 932689 +
      min (low 9 1000000 n 7) 745028 < 2293083 :=
    Grid.triple hn ((show 9 ≤ 14 by decide).trans hn14) u265 rfl rfl rfl
      (by decide +kernel) u265_ok u265_common
  simpa only [Combine.Row.holds, Combine.Row.value, cut265, levels, Quad.pack, one_mul,
    zero_mul, min_self, Nat.add_zero] using h

private def u275 : Three.Data :=
  Gain.make 144 114 162 168171 170041 5795693555572065553088512 2090 47845 103092 2286896 617223 928226 741464

private theorem u275_ok : u275.gained 5795693555572065553088512 1000000 100000000 := by decide +kernel

private theorem u275_common : u275.commonGain 5795693555572065553088512 := by
  intro k s hk hs
  exact NewCarry.f24_19_27 ((show 47049 ≤ u275.t by decide +kernel).trans hk) hs _ _ _

def cut275 : Combine.Row := ⟨⟨1,1,0,1⟩, ⟨617223,928226,0,741464⟩, 2286896⟩

theorem bound275 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut275.holds (levels n) := by
  have h : min (low 9 1000000 n 2) 617223 + min (low 9 1000000 n 3) 928226 +
      min (low 9 1000000 n 7) 741464 < 2286896 :=
    Grid.triple hn ((show 9 ≤ 14 by decide).trans hn14) u275 rfl rfl rfl
      (by decide +kernel) u275_ok u275_common
  simpa only [Combine.Row.holds, Combine.Row.value, cut275, levels, Quad.pack, one_mul,
    zero_mul, min_self, Nat.add_zero] using h

end Erdos699.Peaks.Eight.CommonTriples
