module

public import Erdos699.EightCommonPeaks
public import Erdos699.NineCombine
public import Erdos699.EightOrdCarry237_11_19_19i3000
public import Erdos699.EightOrdCarry237_14_21_24i1400
public import Erdos699.EightOrdCarry237_14_23_23i2600
public import Erdos699.EightOrdCarry237_16_23_25i1600
public import Erdos699.EightOrdCarry237_16_32_29i3000
public import Erdos699.EightOrdCarry237_5_8_8i2200
public import Erdos699.EightOrdCarry237_7_11_11i2400
public import Erdos699.EightOrdCarry237_7_14_12i3000

/-!
# Bounds for the three powers of 2, 3 and 7

The relation 81 = 32 + 49 gives these three-coordinate estimates
independently of the positions of the prime powers.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord1340.Triples
open Nine

set_option Elab.async false
set_option exponentiation.threshold 1000000000
set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

private def u104 : Three.Data :=
  Gain.make 22 38 38 264535 183625 36107342 477 209642 5924 2269957 628929 797465 894586

private theorem u104_ok : u104.gained 36107342 1000000 100000000 := by decide +kernel

private theorem u104_common : u104.commonGain 36107342 := by
  intro k s hk hs
  exact OrdCarry.f237_11_19_19i3000 ((show 198633 ≤ u104.t by decide +kernel).trans hk) hs _ _ _

def cut104 : Combine.Row := ⟨⟨1,1,0,1⟩, ⟨628929,797465,0,894586⟩, 2269957⟩

theorem bound104 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut104.holds (levels n) := by
  have h : min (low 9 1000000 n 2) 628929 + min (low 9 1000000 n 3) 797465 +
      min (low 9 1000000 n 7) 894586 < 2269957 :=
    Grid.triple hn ((show 9 ≤ 14 by decide).trans hn14) u104 rfl rfl rfl
      (by decide +kernel) u104_ok u104_common
  simpa only [Combine.Row.holds, Combine.Row.value, cut104, levels, Quad.pack, one_mul,
    zero_mul, min_self, Nat.add_zero] using h

private def u105 : Three.Data :=
  Gain.make 22 38 38 264535 183625 36107342 483 207038 6018 2254181 621117 787559 883474

private theorem u105_ok : u105.gained 36107342 1000000 100000000 := by decide +kernel

private theorem u105_common : u105.commonGain 36107342 := by
  intro k s hk hs
  exact OrdCarry.f237_11_19_19i3000 ((show 198633 ≤ u105.t by decide +kernel).trans hk) hs _ _ _

def cut105 : Combine.Row := ⟨⟨1,1,0,1⟩, ⟨621117,787559,0,883474⟩, 2254181⟩

theorem bound105 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut105.holds (levels n) := by
  have h : min (low 9 1000000 n 2) 621117 + min (low 9 1000000 n 3) 787559 +
      min (low 9 1000000 n 7) 883474 < 2254181 :=
    Grid.triple hn ((show 9 ≤ 14 by decide).trans hn14) u105 rfl rfl rfl
      (by decide +kernel) u105_ok u105_common
  simpa only [Combine.Row.holds, Combine.Row.value, cut105, levels, Quad.pack, one_mul,
    zero_mul, min_self, Nat.add_zero] using h

private def u106 : Three.Data :=
  Gain.make 22 38 38 264535 183625 36107342 498 200802 6256 2216405 602408 763837 856863

private theorem u106_ok : u106.gained 36107342 1000000 100000000 := by decide +kernel

private theorem u106_common : u106.commonGain 36107342 := by
  intro k s hk hs
  exact OrdCarry.f237_11_19_19i3000 ((show 198633 ≤ u106.t by decide +kernel).trans hk) hs _ _ _

def cut106 : Combine.Row := ⟨⟨1,1,0,1⟩, ⟨602408,763837,0,856863⟩, 2216405⟩

theorem bound106 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut106.holds (levels n) := by
  have h : min (low 9 1000000 n 2) 602408 + min (low 9 1000000 n 3) 763837 +
      min (low 9 1000000 n 7) 856863 < 2216405 :=
    Grid.triple hn ((show 9 ≤ 14 by decide).trans hn14) u106 rfl rfl rfl
      (by decide +kernel) u106_ok u106_common
  simpa only [Combine.Row.holds, Combine.Row.value, cut106, levels, Quad.pack, one_mul,
    zero_mul, min_self, Nat.add_zero] using h

private def u107 : Three.Data :=
  Gain.make 22 38 38 264535 183625 36107342 501 199599 6304 2209122 598801 759263 851732

private theorem u107_ok : u107.gained 36107342 1000000 100000000 := by decide +kernel

private theorem u107_common : u107.commonGain 36107342 := by
  intro k s hk hs
  exact OrdCarry.f237_11_19_19i3000 ((show 198633 ≤ u107.t by decide +kernel).trans hk) hs _ _ _

def cut107 : Combine.Row := ⟨⟨1,1,0,1⟩, ⟨598801,759263,0,851732⟩, 2209122⟩

theorem bound107 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut107.holds (levels n) := by
  have h : min (low 9 1000000 n 2) 598801 + min (low 9 1000000 n 3) 759263 +
      min (low 9 1000000 n 7) 851732 < 2209122 :=
    Grid.triple hn ((show 9 ≤ 14 by decide).trans hn14) u107 rfl rfl rfl
      (by decide +kernel) u107_ok u107_common
  simpa only [Combine.Row.holds, Combine.Row.value, cut107, levels, Quad.pack, one_mul,
    zero_mul, min_self, Nat.add_zero] using h

private def u108 : Three.Data :=
  Gain.make 28 42 48 244721 173087 3552570 556 179855 8117 2330598 629495 866598 908855

private theorem u108_ok : u108.gained 3552570 1000000 100000000 := by decide +kernel

private theorem u108_common : u108.commonGain 3552570 := by
  intro k s hk hs
  exact OrdCarry.f237_14_21_24i1400 ((show 164966 ≤ u108.t by decide +kernel).trans hk) hs _ _ _

def cut108 : Combine.Row := ⟨⟨1,1,0,1⟩, ⟨629495,866598,0,908855⟩, 2330598⟩

theorem bound108 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut108.holds (levels n) := by
  have h : min (low 9 1000000 n 2) 629495 + min (low 9 1000000 n 3) 866598 +
      min (low 9 1000000 n 7) 908855 < 2330598 :=
    Grid.triple hn ((show 9 ≤ 14 by decide).trans hn14) u108 rfl rfl rfl
      (by decide +kernel) u108_ok u108_common
  simpa only [Combine.Row.holds, Combine.Row.value, cut108, levels, Quad.pack, one_mul,
    zero_mul, min_self, Nat.add_zero] using h

private def u109 : Three.Data :=
  Gain.make 28 42 48 244721 173087 3552570 569 175745 8360 2300198 615113 846798 888091

private theorem u109_ok : u109.gained 3552570 1000000 100000000 := by decide +kernel

private theorem u109_common : u109.commonGain 3552570 := by
  intro k s hk hs
  exact OrdCarry.f237_14_21_24i1400 ((show 164966 ≤ u109.t by decide +kernel).trans hk) hs _ _ _

def cut109 : Combine.Row := ⟨⟨1,1,0,1⟩, ⟨615113,846798,0,888091⟩, 2300198⟩

theorem bound109 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut109.holds (levels n) := by
  have h : min (low 9 1000000 n 2) 615113 + min (low 9 1000000 n 3) 846798 +
      min (low 9 1000000 n 7) 888091 < 2300198 :=
    Grid.triple hn ((show 9 ≤ 14 by decide).trans hn14) u109 rfl rfl rfl
      (by decide +kernel) u109_ok u109_common
  simpa only [Combine.Row.holds, Combine.Row.value, cut109, levels, Quad.pack, one_mul,
    zero_mul, min_self, Nat.add_zero] using h

private def u110 : Three.Data :=
  Gain.make 28 42 48 244721 173087 3552570 580 172412 8568 2275539 603447 830738 871248

private theorem u110_ok : u110.gained 3552570 1000000 100000000 := by decide +kernel

private theorem u110_common : u110.commonGain 3552570 := by
  intro k s hk hs
  exact OrdCarry.f237_14_21_24i1400 ((show 164966 ≤ u110.t by decide +kernel).trans hk) hs _ _ _

def cut110 : Combine.Row := ⟨⟨1,1,0,1⟩, ⟨603447,830738,0,871248⟩, 2275539⟩

theorem bound110 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut110.holds (levels n) := by
  have h : min (low 9 1000000 n 2) 603447 + min (low 9 1000000 n 3) 830738 +
      min (low 9 1000000 n 7) 871248 < 2275539 :=
    Grid.triple hn ((show 9 ≤ 14 by decide).trans hn14) u110 rfl rfl rfl
      (by decide +kernel) u110_ok u110_common
  simpa only [Combine.Row.holds, Combine.Row.value, cut110, levels, Quad.pack, one_mul,
    zero_mul, min_self, Nat.add_zero] using h

private def u111 : Three.Data :=
  Gain.make 28 46 46 255096 184798 1727641480 599 166943 8972 2242041 617695 783220 862359

private theorem u111_ok : u111.gained 1727641480 1000000 100000000 := by decide +kernel

private theorem u111_common : u111.commonGain 1727641480 := by
  intro k s hk hs
  exact OrdCarry.f237_14_23_23i2600 ((show 162216 ≤ u111.t by decide +kernel).trans hk) hs _ _ _

def cut111 : Combine.Row := ⟨⟨1,1,0,1⟩, ⟨617695,783220,0,862359⟩, 2242041⟩

theorem bound111 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut111.holds (levels n) := by
  have h : min (low 9 1000000 n 2) 617695 + min (low 9 1000000 n 3) 783220 +
      min (low 9 1000000 n 7) 862359 < 2242041 :=
    Grid.triple hn ((show 9 ≤ 14 by decide).trans hn14) u111 rfl rfl rfl
      (by decide +kernel) u111_ok u111_common
  simpa only [Combine.Row.holds, Combine.Row.value, cut111, levels, Quad.pack, one_mul,
    zero_mul, min_self, Nat.add_zero] using h

private def u112 : Three.Data :=
  Gain.make 28 46 46 255096 184798 1727641480 606 165015 9109 2227694 610560 774173 852398

private theorem u112_ok : u112.gained 1727641480 1000000 100000000 := by decide +kernel

private theorem u112_common : u112.commonGain 1727641480 := by
  intro k s hk hs
  exact OrdCarry.f237_14_23_23i2600 ((show 162216 ≤ u112.t by decide +kernel).trans hk) hs _ _ _

def cut112 : Combine.Row := ⟨⟨1,1,0,1⟩, ⟨610560,774173,0,852398⟩, 2227694⟩

theorem bound112 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut112.holds (levels n) := by
  have h : min (low 9 1000000 n 2) 610560 + min (low 9 1000000 n 3) 774173 +
      min (low 9 1000000 n 7) 852398 < 2227694 :=
    Grid.triple hn ((show 9 ≤ 14 by decide).trans hn14) u112 rfl rfl rfl
      (by decide +kernel) u112_ok u112_common
  simpa only [Combine.Row.holds, Combine.Row.value, cut112, levels, Quad.pack, one_mul,
    zero_mul, min_self, Nat.add_zero] using h

private def u113 : Three.Data :=
  Gain.make 28 46 46 255096 184798 1727641480 607 164743 9128 2225672 609554 772897 850993

private theorem u113_ok : u113.gained 1727641480 1000000 100000000 := by decide +kernel

private theorem u113_common : u113.commonGain 1727641480 := by
  intro k s hk hs
  exact OrdCarry.f237_14_23_23i2600 ((show 162216 ≤ u113.t by decide +kernel).trans hk) hs _ _ _

def cut113 : Combine.Row := ⟨⟨1,1,0,1⟩, ⟨609554,772897,0,850993⟩, 2225672⟩

theorem bound113 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut113.holds (levels n) := by
  have h : min (low 9 1000000 n 2) 609554 + min (low 9 1000000 n 3) 772897 +
      min (low 9 1000000 n 7) 850993 < 2225672 :=
    Grid.triple hn ((show 9 ≤ 14 by decide).trans hn14) u113 rfl rfl rfl
      (by decide +kernel) u113_ok u113_common
  simpa only [Combine.Row.holds, Combine.Row.value, cut113, levels, Quad.pack, one_mul,
    zero_mul, min_self, Nat.add_zero] using h

private def u114 : Three.Data :=
  Gain.make 28 46 46 255096 184798 1727641480 611 163665 9207 2217648 605563 767837 845422

private theorem u114_ok : u114.gained 1727641480 1000000 100000000 := by decide +kernel

private theorem u114_common : u114.commonGain 1727641480 := by
  intro k s hk hs
  exact OrdCarry.f237_14_23_23i2600 ((show 162216 ≤ u114.t by decide +kernel).trans hk) hs _ _ _

def cut114 : Combine.Row := ⟨⟨1,1,0,1⟩, ⟨605563,767837,0,845422⟩, 2217648⟩

theorem bound114 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut114.holds (levels n) := by
  have h : min (low 9 1000000 n 2) 605563 + min (low 9 1000000 n 3) 767837 +
      min (low 9 1000000 n 7) 845422 < 2217648 :=
    Grid.triple hn ((show 9 ≤ 14 by decide).trans hn14) u114 rfl rfl rfl
      (by decide +kernel) u114_ok u114_common
  simpa only [Combine.Row.holds, Combine.Row.value, cut114, levels, Quad.pack, one_mul,
    zero_mul, min_self, Nat.add_zero] using h

private def u115 : Three.Data :=
  Gain.make 32 46 50 235392 179171 21163580 608 164472 9580 2324577 641446 855045 886533

private theorem u115_ok : u115.gained 21163580 1000000 100000000 := by decide +kernel

private theorem u115_common : u115.commonGain 21163580 := by
  intro k s hk hs
  exact OrdCarry.f237_16_23_25i1600 ((show 152077 ≤ u115.t by decide +kernel).trans hk) hs _ _ _

def cut115 : Combine.Row := ⟨⟨1,1,0,1⟩, ⟨641446,855045,0,886533⟩, 2324577⟩

theorem bound115 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut115.holds (levels n) := by
  have h : min (low 9 1000000 n 2) 641446 + min (low 9 1000000 n 3) 855045 +
      min (low 9 1000000 n 7) 886533 < 2324577 :=
    Grid.triple hn ((show 9 ≤ 14 by decide).trans hn14) u115 rfl rfl rfl
      (by decide +kernel) u115_ok u115_common
  simpa only [Combine.Row.holds, Combine.Row.value, cut115, levels, Quad.pack, one_mul,
    zero_mul, min_self, Nat.add_zero] using h

private def u116 : Three.Data :=
  Gain.make 32 46 50 235392 179171 21163580 628 159234 9988 2282393 621018 827814 858299

private theorem u116_ok : u116.gained 21163580 1000000 100000000 := by decide +kernel

private theorem u116_common : u116.commonGain 21163580 := by
  intro k s hk hs
  exact OrdCarry.f237_16_23_25i1600 ((show 152077 ≤ u116.t by decide +kernel).trans hk) hs _ _ _

def cut116 : Combine.Row := ⟨⟨1,1,0,1⟩, ⟨621018,827814,0,858299⟩, 2282393⟩

theorem bound116 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut116.holds (levels n) := by
  have h : min (low 9 1000000 n 2) 621018 + min (low 9 1000000 n 3) 827814 +
      min (low 9 1000000 n 7) 858299 < 2282393 :=
    Grid.triple hn ((show 9 ≤ 14 by decide).trans hn14) u116 rfl rfl rfl
      (by decide +kernel) u116_ok u116_common
  simpa only [Combine.Row.holds, Combine.Row.value, cut116, levels, Quad.pack, one_mul,
    zero_mul, min_self, Nat.add_zero] using h

private def u117 : Three.Data :=
  Gain.make 32 64 58 289984 191336 8647973164 765 130717 14345 2246777 627449 745864 895417

private theorem u117_ok : u117.gained 8647973164 1000000 100000000 := by decide +kernel

private theorem u117_common : u117.commonGain 8647973164 := by
  intro k s hk hs
  exact OrdCarry.f237_16_32_29i3000 ((show 126401 ≤ u117.t by decide +kernel).trans hk) hs _ _ _

def cut117 : Combine.Row := ⟨⟨1,1,0,1⟩, ⟨627449,745864,0,895417⟩, 2246777⟩

theorem bound117 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut117.holds (levels n) := by
  have h : min (low 9 1000000 n 2) 627449 + min (low 9 1000000 n 3) 745864 +
      min (low 9 1000000 n 7) 895417 < 2246777 :=
    Grid.triple hn ((show 9 ≤ 14 by decide).trans hn14) u117 rfl rfl rfl
      (by decide +kernel) u117_ok u117_common
  simpa only [Combine.Row.holds, Combine.Row.value, cut117, levels, Quad.pack, one_mul,
    zero_mul, min_self, Nat.add_zero] using h

private def u118 : Three.Data :=
  Gain.make 32 64 58 289984 191336 8647973164 768 130207 14419 2241907 624999 742951 891920

private theorem u118_ok : u118.gained 8647973164 1000000 100000000 := by decide +kernel

private theorem u118_common : u118.commonGain 8647973164 := by
  intro k s hk hs
  exact OrdCarry.f237_16_32_29i3000 ((show 126401 ≤ u118.t by decide +kernel).trans hk) hs _ _ _

def cut118 : Combine.Row := ⟨⟨1,1,0,1⟩, ⟨624999,742951,0,891920⟩, 2241907⟩

theorem bound118 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut118.holds (levels n) := by
  have h : min (low 9 1000000 n 2) 624999 + min (low 9 1000000 n 3) 742951 +
      min (low 9 1000000 n 7) 891920 < 2241907 :=
    Grid.triple hn ((show 9 ≤ 14 by decide).trans hn14) u118 rfl rfl rfl
      (by decide +kernel) u118_ok u118_common
  simpa only [Combine.Row.holds, Combine.Row.value, cut118, levels, Quad.pack, one_mul,
    zero_mul, min_self, Nat.add_zero] using h

private def u119 : Three.Data :=
  Gain.make 32 64 58 289984 191336 8647973164 771 129700 14494 2237074 622567 740060 888449

private theorem u119_ok : u119.gained 8647973164 1000000 100000000 := by decide +kernel

private theorem u119_common : u119.commonGain 8647973164 := by
  intro k s hk hs
  exact OrdCarry.f237_16_32_29i3000 ((show 126401 ≤ u119.t by decide +kernel).trans hk) hs _ _ _

def cut119 : Combine.Row := ⟨⟨1,1,0,1⟩, ⟨622567,740060,0,888449⟩, 2237074⟩

theorem bound119 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut119.holds (levels n) := by
  have h : min (low 9 1000000 n 2) 622567 + min (low 9 1000000 n 3) 740060 +
      min (low 9 1000000 n 7) 888449 < 2237074 :=
    Grid.triple hn ((show 9 ≤ 14 by decide).trans hn14) u119 rfl rfl rfl
      (by decide +kernel) u119_ok u119_common
  simpa only [Combine.Row.holds, Combine.Row.value, cut119, levels, Quad.pack, one_mul,
    zero_mul, min_self, Nat.add_zero] using h

private def u120 : Three.Data :=
  Gain.make 32 64 58 289984 191336 8647973164 773 129365 14544 2233874 620956 738145 886150

private theorem u120_ok : u120.gained 8647973164 1000000 100000000 := by decide +kernel

private theorem u120_common : u120.commonGain 8647973164 := by
  intro k s hk hs
  exact OrdCarry.f237_16_32_29i3000 ((show 126401 ≤ u120.t by decide +kernel).trans hk) hs _ _ _

def cut120 : Combine.Row := ⟨⟨1,1,0,1⟩, ⟨620956,738145,0,886150⟩, 2233874⟩

theorem bound120 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut120.holds (levels n) := by
  have h : min (low 9 1000000 n 2) 620956 + min (low 9 1000000 n 3) 738145 +
      min (low 9 1000000 n 7) 886150 < 2233874 :=
    Grid.triple hn ((show 9 ≤ 14 by decide).trans hn14) u120 rfl rfl rfl
      (by decide +kernel) u120_ok u120_common
  simpa only [Combine.Row.holds, Combine.Row.value, cut120, levels, Quad.pack, one_mul,
    zero_mul, min_self, Nat.add_zero] using h

private def u121 : Three.Data :=
  Gain.make 32 64 58 289984 191336 8647973164 775 129031 14594 2230690 619353 736240 883864

private theorem u121_ok : u121.gained 8647973164 1000000 100000000 := by decide +kernel

private theorem u121_common : u121.commonGain 8647973164 := by
  intro k s hk hs
  exact OrdCarry.f237_16_32_29i3000 ((show 126401 ≤ u121.t by decide +kernel).trans hk) hs _ _ _

def cut121 : Combine.Row := ⟨⟨1,1,0,1⟩, ⟨619353,736240,0,883864⟩, 2230690⟩

theorem bound121 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut121.holds (levels n) := by
  have h : min (low 9 1000000 n 2) 619353 + min (low 9 1000000 n 3) 736240 +
      min (low 9 1000000 n 7) 883864 < 2230690 :=
    Grid.triple hn ((show 9 ≤ 14 by decide).trans hn14) u121 rfl rfl rfl
      (by decide +kernel) u121_ok u121_common
  simpa only [Combine.Row.holds, Combine.Row.value, cut121, levels, Quad.pack, one_mul,
    zero_mul, min_self, Nat.add_zero] using h

private def u122 : Three.Data :=
  Gain.make 32 64 58 289984 191336 8647973164 776 128864 14619 2229104 618555 735291 882725

private theorem u122_ok : u122.gained 8647973164 1000000 100000000 := by decide +kernel

private theorem u122_common : u122.commonGain 8647973164 := by
  intro k s hk hs
  exact OrdCarry.f237_16_32_29i3000 ((show 126401 ≤ u122.t by decide +kernel).trans hk) hs _ _ _

def cut122 : Combine.Row := ⟨⟨1,1,0,1⟩, ⟨618555,735291,0,882725⟩, 2229104⟩

theorem bound122 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut122.holds (levels n) := by
  have h : min (low 9 1000000 n 2) 618555 + min (low 9 1000000 n 3) 735291 +
      min (low 9 1000000 n 7) 882725 < 2229104 :=
    Grid.triple hn ((show 9 ≤ 14 by decide).trans hn14) u122 rfl rfl rfl
      (by decide +kernel) u122_ok u122_common
  simpa only [Combine.Row.holds, Combine.Row.value, cut122, levels, Quad.pack, one_mul,
    zero_mul, min_self, Nat.add_zero] using h

private def u123 : Three.Data :=
  Gain.make 32 64 58 289984 191336 8647973164 777 128699 14644 2227522 617759 734345 881588

private theorem u123_ok : u123.gained 8647973164 1000000 100000000 := by decide +kernel

private theorem u123_common : u123.commonGain 8647973164 := by
  intro k s hk hs
  exact OrdCarry.f237_16_32_29i3000 ((show 126401 ≤ u123.t by decide +kernel).trans hk) hs _ _ _

def cut123 : Combine.Row := ⟨⟨1,1,0,1⟩, ⟨617759,734345,0,881588⟩, 2227522⟩

theorem bound123 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut123.holds (levels n) := by
  have h : min (low 9 1000000 n 2) 617759 + min (low 9 1000000 n 3) 734345 +
      min (low 9 1000000 n 7) 881588 < 2227522 :=
    Grid.triple hn ((show 9 ≤ 14 by decide).trans hn14) u123 rfl rfl rfl
      (by decide +kernel) u123_ok u123_common
  simpa only [Combine.Row.holds, Combine.Row.value, cut123, levels, Quad.pack, one_mul,
    zero_mul, min_self, Nat.add_zero] using h

private def u124 : Three.Data :=
  Gain.make 32 64 58 289984 191336 8647973164 779 128368 14695 2224370 616173 732460 879325

private theorem u124_ok : u124.gained 8647973164 1000000 100000000 := by decide +kernel

private theorem u124_common : u124.commonGain 8647973164 := by
  intro k s hk hs
  exact OrdCarry.f237_16_32_29i3000 ((show 126401 ≤ u124.t by decide +kernel).trans hk) hs _ _ _

def cut124 : Combine.Row := ⟨⟨1,1,0,1⟩, ⟨616173,732460,0,879325⟩, 2224370⟩

theorem bound124 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut124.holds (levels n) := by
  have h : min (low 9 1000000 n 2) 616173 + min (low 9 1000000 n 3) 732460 +
      min (low 9 1000000 n 7) 879325 < 2224370 :=
    Grid.triple hn ((show 9 ≤ 14 by decide).trans hn14) u124 rfl rfl rfl
      (by decide +kernel) u124_ok u124_common
  simpa only [Combine.Row.holds, Combine.Row.value, cut124, levels, Quad.pack, one_mul,
    zero_mul, min_self, Nat.add_zero] using h

private def u125 : Three.Data :=
  Gain.make 32 64 58 289984 191336 8647973164 780 128204 14720 2222801 615383 731521 878198

private theorem u125_ok : u125.gained 8647973164 1000000 100000000 := by decide +kernel

private theorem u125_common : u125.commonGain 8647973164 := by
  intro k s hk hs
  exact OrdCarry.f237_16_32_29i3000 ((show 126401 ≤ u125.t by decide +kernel).trans hk) hs _ _ _

def cut125 : Combine.Row := ⟨⟨1,1,0,1⟩, ⟨615383,731521,0,878198⟩, 2222801⟩

theorem bound125 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut125.holds (levels n) := by
  have h : min (low 9 1000000 n 2) 615383 + min (low 9 1000000 n 3) 731521 +
      min (low 9 1000000 n 7) 878198 < 2222801 :=
    Grid.triple hn ((show 9 ≤ 14 by decide).trans hn14) u125 rfl rfl rfl
      (by decide +kernel) u125_ok u125_common
  simpa only [Combine.Row.holds, Combine.Row.value, cut125, levels, Quad.pack, one_mul,
    zero_mul, min_self, Nat.add_zero] using h

private def u126 : Three.Data :=
  Gain.make 32 64 58 289984 191336 8647973164 781 128039 14745 2221235 614595 730584 877073

private theorem u126_ok : u126.gained 8647973164 1000000 100000000 := by decide +kernel

private theorem u126_common : u126.commonGain 8647973164 := by
  intro k s hk hs
  exact OrdCarry.f237_16_32_29i3000 ((show 126401 ≤ u126.t by decide +kernel).trans hk) hs _ _ _

def cut126 : Combine.Row := ⟨⟨1,1,0,1⟩, ⟨614595,730584,0,877073⟩, 2221235⟩

theorem bound126 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut126.holds (levels n) := by
  have h : min (low 9 1000000 n 2) 614595 + min (low 9 1000000 n 3) 730584 +
      min (low 9 1000000 n 7) 877073 < 2221235 :=
    Grid.triple hn ((show 9 ≤ 14 by decide).trans hn14) u126 rfl rfl rfl
      (by decide +kernel) u126_ok u126_common
  simpa only [Combine.Row.holds, Combine.Row.value, cut126, levels, Quad.pack, one_mul,
    zero_mul, min_self, Nat.add_zero] using h

private def u127 : Three.Data :=
  Gain.make 20 32 32 250308 185442 2741907 425 235293 4673 2227472 611763 775699 845509

private theorem u127_ok : u127.gained 2741907 1000000 100000000 := by decide +kernel

private theorem u127_common : u127.commonGain 2741907 := by
  intro k s hk hs
  exact OrdCarry.f237_5_8_8i2200 ((show 231740 ≤ u127.t by decide +kernel).trans hk) hs _ _ _

def cut127 : Combine.Row := ⟨⟨1,1,0,1⟩, ⟨611763,775699,0,845509⟩, 2227472⟩

theorem bound127 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut127.holds (levels n) := by
  have h : min (low 9 1000000 n 2) 611763 + min (low 9 1000000 n 3) 775699 +
      min (low 9 1000000 n 7) 845509 < 2227472 :=
    Grid.triple hn ((show 9 ≤ 14 by decide).trans hn14) u127 rfl rfl rfl
      (by decide +kernel) u127_ok u127_common
  simpa only [Combine.Row.holds, Combine.Row.value, cut127, levels, Quad.pack, one_mul,
    zero_mul, min_self, Nat.add_zero] using h

private def u128 : Three.Data :=
  Gain.make 20 32 32 250308 185442 2741907 426 234740 4686 2224591 610327 773878 843524

private theorem u128_ok : u128.gained 2741907 1000000 100000000 := by decide +kernel

private theorem u128_common : u128.commonGain 2741907 := by
  intro k s hk hs
  exact OrdCarry.f237_5_8_8i2200 ((show 231740 ≤ u128.t by decide +kernel).trans hk) hs _ _ _

def cut128 : Combine.Row := ⟨⟨1,1,0,1⟩, ⟨610327,773878,0,843524⟩, 2224591⟩

theorem bound128 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut128.holds (levels n) := by
  have h : min (low 9 1000000 n 2) 610327 + min (low 9 1000000 n 3) 773878 +
      min (low 9 1000000 n 7) 843524 < 2224591 :=
    Grid.triple hn ((show 9 ≤ 14 by decide).trans hn14) u128 rfl rfl rfl
      (by decide +kernel) u128_ok u128_common
  simpa only [Combine.Row.holds, Combine.Row.value, cut128, levels, Quad.pack, one_mul,
    zero_mul, min_self, Nat.add_zero] using h

private def u129 : Three.Data :=
  Gain.make 28 44 44 247117 185893 773268556 589 169778 8612 2224390 611204 774990 838870

private theorem u129_ok : u129.gained 773268556 1000000 100000000 := by decide +kernel

private theorem u129_common : u129.commonGain 773268556 := by
  intro k s hk hs
  exact OrdCarry.f237_7_11_11i2400 ((show 167810 ≤ u129.t by decide +kernel).trans hk) hs _ _ _

def cut129 : Combine.Row := ⟨⟨1,1,0,1⟩, ⟨611204,774990,0,838870⟩, 2224390⟩

theorem bound129 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut129.holds (levels n) := by
  have h : min (low 9 1000000 n 2) 611204 + min (low 9 1000000 n 3) 774990 +
      min (low 9 1000000 n 7) 838870 < 2224390 :=
    Grid.triple hn ((show 9 ≤ 14 by decide).trans hn14) u129 rfl rfl rfl
      (by decide +kernel) u129_ok u129_common
  simpa only [Combine.Row.holds, Combine.Row.value, cut129, levels, Quad.pack, one_mul,
    zero_mul, min_self, Nat.add_zero] using h

private def u130 : Three.Data :=
  Gain.make 21 42 36 287330 197942 766126 496 201611 6284 2242144 635079 728571 882958

private theorem u130_ok : u130.gained 766126 1000000 100000000 := by decide +kernel

private theorem u130_common : u130.commonGain 766126 := by
  intro k s hk hs
  exact OrdCarry.f237_7_14_12i3000 ((show 196627 ≤ u130.t by decide +kernel).trans hk) hs _ _ _

def cut130 : Combine.Row := ⟨⟨1,1,0,1⟩, ⟨635079,728571,0,882958⟩, 2242144⟩

theorem bound130 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut130.holds (levels n) := by
  have h : min (low 9 1000000 n 2) 635079 + min (low 9 1000000 n 3) 728571 +
      min (low 9 1000000 n 7) 882958 < 2242144 :=
    Grid.triple hn ((show 9 ≤ 14 by decide).trans hn14) u130 rfl rfl rfl
      (by decide +kernel) u130_ok u130_common
  simpa only [Combine.Row.holds, Combine.Row.value, cut130, levels, Quad.pack, one_mul,
    zero_mul, min_self, Nat.add_zero] using h

private def u131 : Three.Data :=
  Gain.make 21 42 36 287330 197942 766126 497 201206 6300 2239644 633801 727105 881181

private theorem u131_ok : u131.gained 766126 1000000 100000000 := by decide +kernel

private theorem u131_common : u131.commonGain 766126 := by
  intro k s hk hs
  exact OrdCarry.f237_7_14_12i3000 ((show 196627 ≤ u131.t by decide +kernel).trans hk) hs _ _ _

def cut131 : Combine.Row := ⟨⟨1,1,0,1⟩, ⟨633801,727105,0,881181⟩, 2239644⟩

theorem bound131 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut131.holds (levels n) := by
  have h : min (low 9 1000000 n 2) 633801 + min (low 9 1000000 n 3) 727105 +
      min (low 9 1000000 n 7) 881181 < 2239644 :=
    Grid.triple hn ((show 9 ≤ 14 by decide).trans hn14) u131 rfl rfl rfl
      (by decide +kernel) u131_ok u131_common
  simpa only [Combine.Row.holds, Combine.Row.value, cut131, levels, Quad.pack, one_mul,
    zero_mul, min_self, Nat.add_zero] using h

private def u132 : Three.Data :=
  Gain.make 21 42 36 287330 197942 766126 498 200802 6317 2237155 632529 725645 879412

private theorem u132_ok : u132.gained 766126 1000000 100000000 := by decide +kernel

private theorem u132_common : u132.commonGain 766126 := by
  intro k s hk hs
  exact OrdCarry.f237_7_14_12i3000 ((show 196627 ≤ u132.t by decide +kernel).trans hk) hs _ _ _

def cut132 : Combine.Row := ⟨⟨1,1,0,1⟩, ⟨632529,725645,0,879412⟩, 2237155⟩

theorem bound132 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut132.holds (levels n) := by
  have h : min (low 9 1000000 n 2) 632529 + min (low 9 1000000 n 3) 725645 +
      min (low 9 1000000 n 7) 879412 < 2237155 :=
    Grid.triple hn ((show 9 ≤ 14 by decide).trans hn14) u132 rfl rfl rfl
      (by decide +kernel) u132_ok u132_common
  simpa only [Combine.Row.holds, Combine.Row.value, cut132, levels, Quad.pack, one_mul,
    zero_mul, min_self, Nat.add_zero] using h

end Erdos699.Peaks.Eight.Ord1340.Triples
