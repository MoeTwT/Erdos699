module

public import Erdos699.EightCommonPeaks
public import Erdos699.NineCombine
public import Erdos699.EightOrdCarry237_13_20_26i2250
public import Erdos699.EightOrdCarry237_14_21_24i1400
public import Erdos699.EightOrdCarry237_16_23_25i1600

/-!
# Bounds for the three powers of 2, 3 and 7

The relation 81 = 32 + 49 gives these three-coordinate estimates
independently of the positions of the prime powers.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord7021.Triples
open Nine

set_option Elab.async false
set_option exponentiation.threshold 1000000000
set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

private def u103 : Three.Data :=
  Gain.make 26 40 52 255590 160795 794529 590 169490 8797 2263711 559321 838149 875514

private theorem u103_ok : u103.gained 794529 1000000 100000000 := by decide +kernel

private theorem u103_common : u103.commonGain 794529 := by
  intro k s hk hs
  exact OrdCarry.f237_13_20_26i2250 ((show 164966 ≤ u103.t by decide +kernel).trans hk) hs _ _ _

def cut103 : Combine.Row := ⟨⟨1,1,0,1⟩, ⟨559321,838149,0,875514⟩, 2263711⟩

theorem bound103 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut103.holds (levels n) := by
  have h : min (low 9 1000000 n 2) 559321 + min (low 9 1000000 n 3) 838149 +
      min (low 9 1000000 n 7) 875514 < 2263711 :=
    Grid.triple hn ((show 9 ≤ 14 by decide).trans hn14) u103 rfl rfl rfl
      (by decide +kernel) u103_ok u103_common
  simpa only [Combine.Row.holds, Combine.Row.value, cut103, levels, Quad.pack, one_mul,
    zero_mul, min_self, Nat.add_zero] using h

private def u104 : Three.Data :=
  Gain.make 28 42 48 244721 173087 3552570 531 188322 7661 2393243 659132 907398 951645

private theorem u104_ok : u104.gained 3552570 1000000 100000000 := by decide +kernel

private theorem u104_common : u104.commonGain 3552570 := by
  intro k s hk hs
  exact OrdCarry.f237_14_21_24i1400 ((show 164966 ≤ u104.t by decide +kernel).trans hk) hs _ _ _

def cut104 : Combine.Row := ⟨⟨1,1,0,1⟩, ⟨659132,907398,0,951645⟩, 2393243⟩

theorem bound104 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut104.holds (levels n) := by
  have h : min (low 9 1000000 n 2) 659132 + min (low 9 1000000 n 3) 907398 +
      min (low 9 1000000 n 7) 951645 < 2393243 :=
    Grid.triple hn ((show 9 ≤ 14 by decide).trans hn14) u104 rfl rfl rfl
      (by decide +kernel) u104_ok u104_common
  simpa only [Combine.Row.holds, Combine.Row.value, cut104, levels, Quad.pack, one_mul,
    zero_mul, min_self, Nat.add_zero] using h

private def u105 : Three.Data :=
  Gain.make 28 42 48 244721 173087 3552570 535 186914 7733 2382826 654204 900614 944530

private theorem u105_ok : u105.gained 3552570 1000000 100000000 := by decide +kernel

private theorem u105_common : u105.commonGain 3552570 := by
  intro k s hk hs
  exact OrdCarry.f237_14_21_24i1400 ((show 164966 ≤ u105.t by decide +kernel).trans hk) hs _ _ _

def cut105 : Combine.Row := ⟨⟨1,1,0,1⟩, ⟨654204,900614,0,944530⟩, 2382826⟩

theorem bound105 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut105.holds (levels n) := by
  have h : min (low 9 1000000 n 2) 654204 + min (low 9 1000000 n 3) 900614 +
      min (low 9 1000000 n 7) 944530 < 2382826 :=
    Grid.triple hn ((show 9 ≤ 14 by decide).trans hn14) u105 rfl rfl rfl
      (by decide +kernel) u105_ok u105_common
  simpa only [Combine.Row.holds, Combine.Row.value, cut105, levels, Quad.pack, one_mul,
    zero_mul, min_self, Nat.add_zero] using h

private def u106 : Three.Data :=
  Gain.make 28 42 48 244721 173087 3552570 538 185872 7787 2375115 650556 895592 939263

private theorem u106_ok : u106.gained 3552570 1000000 100000000 := by decide +kernel

private theorem u106_common : u106.commonGain 3552570 := by
  intro k s hk hs
  exact OrdCarry.f237_14_21_24i1400 ((show 164966 ≤ u106.t by decide +kernel).trans hk) hs _ _ _

def cut106 : Combine.Row := ⟨⟨1,1,0,1⟩, ⟨650556,895592,0,939263⟩, 2375115⟩

theorem bound106 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut106.holds (levels n) := by
  have h : min (low 9 1000000 n 2) 650556 + min (low 9 1000000 n 3) 895592 +
      min (low 9 1000000 n 7) 939263 < 2375115 :=
    Grid.triple hn ((show 9 ≤ 14 by decide).trans hn14) u106 rfl rfl rfl
      (by decide +kernel) u106_ok u106_common
  simpa only [Combine.Row.holds, Combine.Row.value, cut106, levels, Quad.pack, one_mul,
    zero_mul, min_self, Nat.add_zero] using h

private def u107 : Three.Data :=
  Gain.make 28 42 48 244721 173087 3552570 580 172412 8568 2275539 603447 830738 871248

private theorem u107_ok : u107.gained 3552570 1000000 100000000 := by decide +kernel

private theorem u107_common : u107.commonGain 3552570 := by
  intro k s hk hs
  exact OrdCarry.f237_14_21_24i1400 ((show 164966 ≤ u107.t by decide +kernel).trans hk) hs _ _ _

def cut107 : Combine.Row := ⟨⟨1,1,0,1⟩, ⟨603447,830738,0,871248⟩, 2275539⟩

theorem bound107 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut107.holds (levels n) := by
  have h : min (low 9 1000000 n 2) 603447 + min (low 9 1000000 n 3) 830738 +
      min (low 9 1000000 n 7) 871248 < 2275539 :=
    Grid.triple hn ((show 9 ≤ 14 by decide).trans hn14) u107 rfl rfl rfl
      (by decide +kernel) u107_ok u107_common
  simpa only [Combine.Row.holds, Combine.Row.value, cut107, levels, Quad.pack, one_mul,
    zero_mul, min_self, Nat.add_zero] using h

private def u108 : Three.Data :=
  Gain.make 28 42 48 244721 173087 3552570 587 170356 8701 2260329 596251 820832 860858

private theorem u108_ok : u108.gained 3552570 1000000 100000000 := by decide +kernel

private theorem u108_common : u108.commonGain 3552570 := by
  intro k s hk hs
  exact OrdCarry.f237_14_21_24i1400 ((show 164966 ≤ u108.t by decide +kernel).trans hk) hs _ _ _

def cut108 : Combine.Row := ⟨⟨1,1,0,1⟩, ⟨596251,820832,0,860858⟩, 2260329⟩

theorem bound108 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut108.holds (levels n) := by
  have h : min (low 9 1000000 n 2) 596251 + min (low 9 1000000 n 3) 820832 +
      min (low 9 1000000 n 7) 860858 < 2260329 :=
    Grid.triple hn ((show 9 ≤ 14 by decide).trans hn14) u108 rfl rfl rfl
      (by decide +kernel) u108_ok u108_common
  simpa only [Combine.Row.holds, Combine.Row.value, cut108, levels, Quad.pack, one_mul,
    zero_mul, min_self, Nat.add_zero] using h

private def u109 : Three.Data :=
  Gain.make 28 42 48 244721 173087 3552570 591 169203 8778 2251799 592215 815276 855031

private theorem u109_ok : u109.gained 3552570 1000000 100000000 := by decide +kernel

private theorem u109_common : u109.commonGain 3552570 := by
  intro k s hk hs
  exact OrdCarry.f237_14_21_24i1400 ((show 164966 ≤ u109.t by decide +kernel).trans hk) hs _ _ _

def cut109 : Combine.Row := ⟨⟨1,1,0,1⟩, ⟨592215,815276,0,855031⟩, 2251799⟩

theorem bound109 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut109.holds (levels n) := by
  have h : min (low 9 1000000 n 2) 592215 + min (low 9 1000000 n 3) 815276 +
      min (low 9 1000000 n 7) 855031 < 2251799 :=
    Grid.triple hn ((show 9 ≤ 14 by decide).trans hn14) u109 rfl rfl rfl
      (by decide +kernel) u109_ok u109_common
  simpa only [Combine.Row.holds, Combine.Row.value, cut109, levels, Quad.pack, one_mul,
    zero_mul, min_self, Nat.add_zero] using h

private def u110 : Three.Data :=
  Gain.make 28 42 48 244721 173087 3552570 597 167503 8893 2239218 586263 807083 846438

private theorem u110_ok : u110.gained 3552570 1000000 100000000 := by decide +kernel

private theorem u110_common : u110.commonGain 3552570 := by
  intro k s hk hs
  exact OrdCarry.f237_14_21_24i1400 ((show 164966 ≤ u110.t by decide +kernel).trans hk) hs _ _ _

def cut110 : Combine.Row := ⟨⟨1,1,0,1⟩, ⟨586263,807083,0,846438⟩, 2239218⟩

theorem bound110 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut110.holds (levels n) := by
  have h : min (low 9 1000000 n 2) 586263 + min (low 9 1000000 n 3) 807083 +
      min (low 9 1000000 n 7) 846438 < 2239218 :=
    Grid.triple hn ((show 9 ≤ 14 by decide).trans hn14) u110 rfl rfl rfl
      (by decide +kernel) u110_ok u110_common
  simpa only [Combine.Row.holds, Combine.Row.value, cut110, levels, Quad.pack, one_mul,
    zero_mul, min_self, Nat.add_zero] using h

private def u111 : Three.Data :=
  Gain.make 32 46 50 235392 179171 21163580 580 172412 9022 2388521 672412 896323 929331

private theorem u111_ok : u111.gained 21163580 1000000 100000000 := by decide +kernel

private theorem u111_common : u111.commonGain 21163580 := by
  intro k s hk hs
  exact OrdCarry.f237_16_23_25i1600 ((show 152077 ≤ u111.t by decide +kernel).trans hk) hs _ _ _

def cut111 : Combine.Row := ⟨⟨1,1,0,1⟩, ⟨672412,896323,0,929331⟩, 2388521⟩

theorem bound111 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut111.holds (levels n) := by
  have h : min (low 9 1000000 n 2) 672412 + min (low 9 1000000 n 3) 896323 +
      min (low 9 1000000 n 7) 929331 < 2388521 :=
    Grid.triple hn ((show 9 ≤ 14 by decide).trans hn14) u111 rfl rfl rfl
      (by decide +kernel) u111_ok u111_common
  simpa only [Combine.Row.holds, Combine.Row.value, cut111, levels, Quad.pack, one_mul,
    zero_mul, min_self, Nat.add_zero] using h

private def u112 : Three.Data :=
  Gain.make 32 46 50 235392 179171 21163580 608 164472 9580 2324577 641446 855045 886533

private theorem u112_ok : u112.gained 21163580 1000000 100000000 := by decide +kernel

private theorem u112_common : u112.commonGain 21163580 := by
  intro k s hk hs
  exact OrdCarry.f237_16_23_25i1600 ((show 152077 ≤ u112.t by decide +kernel).trans hk) hs _ _ _

def cut112 : Combine.Row := ⟨⟨1,1,0,1⟩, ⟨641446,855045,0,886533⟩, 2324577⟩

theorem bound112 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut112.holds (levels n) := by
  have h : min (low 9 1000000 n 2) 641446 + min (low 9 1000000 n 3) 855045 +
      min (low 9 1000000 n 7) 886533 < 2324577 :=
    Grid.triple hn ((show 9 ≤ 14 by decide).trans hn14) u112 rfl rfl rfl
      (by decide +kernel) u112_ok u112_common
  simpa only [Combine.Row.holds, Combine.Row.value, cut112, levels, Quad.pack, one_mul,
    zero_mul, min_self, Nat.add_zero] using h

private def u113 : Three.Data :=
  Gain.make 32 46 50 235392 179171 21163580 628 159234 9988 2282393 621018 827814 858299

private theorem u113_ok : u113.gained 21163580 1000000 100000000 := by decide +kernel

private theorem u113_common : u113.commonGain 21163580 := by
  intro k s hk hs
  exact OrdCarry.f237_16_23_25i1600 ((show 152077 ≤ u113.t by decide +kernel).trans hk) hs _ _ _

def cut113 : Combine.Row := ⟨⟨1,1,0,1⟩, ⟨621018,827814,0,858299⟩, 2282393⟩

theorem bound113 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut113.holds (levels n) := by
  have h : min (low 9 1000000 n 2) 621018 + min (low 9 1000000 n 3) 827814 +
      min (low 9 1000000 n 7) 858299 < 2282393 :=
    Grid.triple hn ((show 9 ≤ 14 by decide).trans hn14) u113 rfl rfl rfl
      (by decide +kernel) u113_ok u113_common
  simpa only [Combine.Row.holds, Combine.Row.value, cut113, levels, Quad.pack, one_mul,
    zero_mul, min_self, Nat.add_zero] using h

private def u114 : Three.Data :=
  Gain.make 32 46 50 235392 179171 21163580 634 157727 10112 2270257 615140 819980 850176

private theorem u114_ok : u114.gained 21163580 1000000 100000000 := by decide +kernel

private theorem u114_common : u114.commonGain 21163580 := by
  intro k s hk hs
  exact OrdCarry.f237_16_23_25i1600 ((show 152077 ≤ u114.t by decide +kernel).trans hk) hs _ _ _

def cut114 : Combine.Row := ⟨⟨1,1,0,1⟩, ⟨615140,819980,0,850176⟩, 2270257⟩

theorem bound114 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut114.holds (levels n) := by
  have h : min (low 9 1000000 n 2) 615140 + min (low 9 1000000 n 3) 819980 +
      min (low 9 1000000 n 7) 850176 < 2270257 :=
    Grid.triple hn ((show 9 ≤ 14 by decide).trans hn14) u114 rfl rfl rfl
      (by decide +kernel) u114_ok u114_common
  simpa only [Combine.Row.holds, Combine.Row.value, cut114, levels, Quad.pack, one_mul,
    zero_mul, min_self, Nat.add_zero] using h

private def u115 : Three.Data :=
  Gain.make 32 46 50 235392 179171 21163580 636 157231 10154 2266263 613206 817402 847503

private theorem u115_ok : u115.gained 21163580 1000000 100000000 := by decide +kernel

private theorem u115_common : u115.commonGain 21163580 := by
  intro k s hk hs
  exact OrdCarry.f237_16_23_25i1600 ((show 152077 ≤ u115.t by decide +kernel).trans hk) hs _ _ _

def cut115 : Combine.Row := ⟨⟨1,1,0,1⟩, ⟨613206,817402,0,847503⟩, 2266263⟩

theorem bound115 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut115.holds (levels n) := by
  have h : min (low 9 1000000 n 2) 613206 + min (low 9 1000000 n 3) 817402 +
      min (low 9 1000000 n 7) 847503 < 2266263 :=
    Grid.triple hn ((show 9 ≤ 14 by decide).trans hn14) u115 rfl rfl rfl
      (by decide +kernel) u115_ok u115_common
  simpa only [Combine.Row.holds, Combine.Row.value, cut115, levels, Quad.pack, one_mul,
    zero_mul, min_self, Nat.add_zero] using h

end Erdos699.Peaks.Eight.Ord7021.Triples
