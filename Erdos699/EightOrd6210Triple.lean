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
namespace Erdos699.Peaks.Eight.Ord6210.Triples
open Nine

set_option Elab.async false
set_option exponentiation.threshold 1000000000
set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

private def u151 : Three.Data :=
  Gain.make 26 40 52 255590 160795 794529 581 172116 8624 2283287 567985 851133 889076

private theorem u151_ok : u151.gained 794529 1000000 100000000 := by decide +kernel

private theorem u151_common : u151.commonGain 794529 := by
  intro k s hk hs
  exact OrdCarry.f237_13_20_26i2250 ((show 164966 ≤ u151.t by decide +kernel).trans hk) hs _ _ _

def cut151 : Combine.Row := ⟨⟨1,1,0,1⟩, ⟨567985,851133,0,889076⟩, 2283287⟩

theorem bound151 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut151.holds (levels n) := by
  have h : min (low 9 1000000 n 2) 567985 + min (low 9 1000000 n 3) 851133 +
      min (low 9 1000000 n 7) 889076 < 2283287 :=
    Grid.triple hn ((show 9 ≤ 14 by decide).trans hn14) u151 rfl rfl rfl
      (by decide +kernel) u151_ok u151_common
  simpa only [Combine.Row.holds, Combine.Row.value, cut151, levels, Quad.pack, one_mul,
    zero_mul, min_self, Nat.add_zero] using h

private def u152 : Three.Data :=
  Gain.make 26 40 52 255590 160795 794529 582 171820 8644 2281082 567009 849670 887548

private theorem u152_ok : u152.gained 794529 1000000 100000000 := by decide +kernel

private theorem u152_common : u152.commonGain 794529 := by
  intro k s hk hs
  exact OrdCarry.f237_13_20_26i2250 ((show 164966 ≤ u152.t by decide +kernel).trans hk) hs _ _ _

def cut152 : Combine.Row := ⟨⟨1,1,0,1⟩, ⟨567009,849670,0,887548⟩, 2281082⟩

theorem bound152 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut152.holds (levels n) := by
  have h : min (low 9 1000000 n 2) 567009 + min (low 9 1000000 n 3) 849670 +
      min (low 9 1000000 n 7) 887548 < 2281082 :=
    Grid.triple hn ((show 9 ≤ 14 by decide).trans hn14) u152 rfl rfl rfl
      (by decide +kernel) u152_ok u152_common
  simpa only [Combine.Row.holds, Combine.Row.value, cut152, levels, Quad.pack, one_mul,
    zero_mul, min_self, Nat.add_zero] using h

private def u153 : Three.Data :=
  Gain.make 26 40 52 255590 160795 794529 583 171525 8663 2278884 566036 848213 886026

private theorem u153_ok : u153.gained 794529 1000000 100000000 := by decide +kernel

private theorem u153_common : u153.commonGain 794529 := by
  intro k s hk hs
  exact OrdCarry.f237_13_20_26i2250 ((show 164966 ≤ u153.t by decide +kernel).trans hk) hs _ _ _

def cut153 : Combine.Row := ⟨⟨1,1,0,1⟩, ⟨566036,848213,0,886026⟩, 2278884⟩

theorem bound153 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut153.holds (levels n) := by
  have h : min (low 9 1000000 n 2) 566036 + min (low 9 1000000 n 3) 848213 +
      min (low 9 1000000 n 7) 886026 < 2278884 :=
    Grid.triple hn ((show 9 ≤ 14 by decide).trans hn14) u153 rfl rfl rfl
      (by decide +kernel) u153_ok u153_common
  simpa only [Combine.Row.holds, Combine.Row.value, cut153, levels, Quad.pack, one_mul,
    zero_mul, min_self, Nat.add_zero] using h

private def u154 : Three.Data :=
  Gain.make 26 40 52 255590 160795 794529 584 171231 8682 2276694 565067 846760 884509

private theorem u154_ok : u154.gained 794529 1000000 100000000 := by decide +kernel

private theorem u154_common : u154.commonGain 794529 := by
  intro k s hk hs
  exact OrdCarry.f237_13_20_26i2250 ((show 164966 ≤ u154.t by decide +kernel).trans hk) hs _ _ _

def cut154 : Combine.Row := ⟨⟨1,1,0,1⟩, ⟨565067,846760,0,884509⟩, 2276694⟩

theorem bound154 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut154.holds (levels n) := by
  have h : min (low 9 1000000 n 2) 565067 + min (low 9 1000000 n 3) 846760 +
      min (low 9 1000000 n 7) 884509 < 2276694 :=
    Grid.triple hn ((show 9 ≤ 14 by decide).trans hn14) u154 rfl rfl rfl
      (by decide +kernel) u154_ok u154_common
  simpa only [Combine.Row.holds, Combine.Row.value, cut154, levels, Quad.pack, one_mul,
    zero_mul, min_self, Nat.add_zero] using h

private def u155 : Three.Data :=
  Gain.make 26 40 52 255590 160795 794529 586 170647 8720 2272337 563138 843870 881490

private theorem u155_ok : u155.gained 794529 1000000 100000000 := by decide +kernel

private theorem u155_common : u155.commonGain 794529 := by
  intro k s hk hs
  exact OrdCarry.f237_13_20_26i2250 ((show 164966 ≤ u155.t by decide +kernel).trans hk) hs _ _ _

def cut155 : Combine.Row := ⟨⟨1,1,0,1⟩, ⟨563138,843870,0,881490⟩, 2272337⟩

theorem bound155 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut155.holds (levels n) := by
  have h : min (low 9 1000000 n 2) 563138 + min (low 9 1000000 n 3) 843870 +
      min (low 9 1000000 n 7) 881490 < 2272337 :=
    Grid.triple hn ((show 9 ≤ 14 by decide).trans hn14) u155 rfl rfl rfl
      (by decide +kernel) u155_ok u155_common
  simpa only [Combine.Row.holds, Combine.Row.value, cut155, levels, Quad.pack, one_mul,
    zero_mul, min_self, Nat.add_zero] using h

private def u156 : Three.Data :=
  Gain.make 26 40 52 255590 160795 794529 589 169778 8778 2265857 560270 839572 877000

private theorem u156_ok : u156.gained 794529 1000000 100000000 := by decide +kernel

private theorem u156_common : u156.commonGain 794529 := by
  intro k s hk hs
  exact OrdCarry.f237_13_20_26i2250 ((show 164966 ≤ u156.t by decide +kernel).trans hk) hs _ _ _

def cut156 : Combine.Row := ⟨⟨1,1,0,1⟩, ⟨560270,839572,0,877000⟩, 2265857⟩

theorem bound156 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut156.holds (levels n) := by
  have h : min (low 9 1000000 n 2) 560270 + min (low 9 1000000 n 3) 839572 +
      min (low 9 1000000 n 7) 877000 < 2265857 :=
    Grid.triple hn ((show 9 ≤ 14 by decide).trans hn14) u156 rfl rfl rfl
      (by decide +kernel) u156_ok u156_common
  simpa only [Combine.Row.holds, Combine.Row.value, cut156, levels, Quad.pack, one_mul,
    zero_mul, min_self, Nat.add_zero] using h

private def u157 : Three.Data :=
  Gain.make 26 40 52 255590 160795 794529 590 169490 8797 2263711 559321 838149 875514

private theorem u157_ok : u157.gained 794529 1000000 100000000 := by decide +kernel

private theorem u157_common : u157.commonGain 794529 := by
  intro k s hk hs
  exact OrdCarry.f237_13_20_26i2250 ((show 164966 ≤ u157.t by decide +kernel).trans hk) hs _ _ _

def cut157 : Combine.Row := ⟨⟨1,1,0,1⟩, ⟨559321,838149,0,875514⟩, 2263711⟩

theorem bound157 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut157.holds (levels n) := by
  have h : min (low 9 1000000 n 2) 559321 + min (low 9 1000000 n 3) 838149 +
      min (low 9 1000000 n 7) 875514 < 2263711 :=
    Grid.triple hn ((show 9 ≤ 14 by decide).trans hn14) u157 rfl rfl rfl
      (by decide +kernel) u157_ok u157_common
  simpa only [Combine.Row.holds, Combine.Row.value, cut157, levels, Quad.pack, one_mul,
    zero_mul, min_self, Nat.add_zero] using h

private def u158 : Three.Data :=
  Gain.make 26 40 52 255590 160795 794529 595 168066 8893 2253092 554620 831106 868156

private theorem u158_ok : u158.gained 794529 1000000 100000000 := by decide +kernel

private theorem u158_common : u158.commonGain 794529 := by
  intro k s hk hs
  exact OrdCarry.f237_13_20_26i2250 ((show 164966 ≤ u158.t by decide +kernel).trans hk) hs _ _ _

def cut158 : Combine.Row := ⟨⟨1,1,0,1⟩, ⟨554620,831106,0,868156⟩, 2253092⟩

theorem bound158 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut158.holds (levels n) := by
  have h : min (low 9 1000000 n 2) 554620 + min (low 9 1000000 n 3) 831106 +
      min (low 9 1000000 n 7) 868156 < 2253092 :=
    Grid.triple hn ((show 9 ≤ 14 by decide).trans hn14) u158 rfl rfl rfl
      (by decide +kernel) u158_ok u158_common
  simpa only [Combine.Row.holds, Combine.Row.value, cut158, levels, Quad.pack, one_mul,
    zero_mul, min_self, Nat.add_zero] using h

private def u159 : Three.Data :=
  Gain.make 28 42 48 244721 173087 3552570 586 170647 8682 2262480 597268 822233 862327

private theorem u159_ok : u159.gained 3552570 1000000 100000000 := by decide +kernel

private theorem u159_common : u159.commonGain 3552570 := by
  intro k s hk hs
  exact OrdCarry.f237_14_21_24i1400 ((show 164966 ≤ u159.t by decide +kernel).trans hk) hs _ _ _

def cut159 : Combine.Row := ⟨⟨1,1,0,1⟩, ⟨597268,822233,0,862327⟩, 2262480⟩

theorem bound159 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut159.holds (levels n) := by
  have h : min (low 9 1000000 n 2) 597268 + min (low 9 1000000 n 3) 822233 +
      min (low 9 1000000 n 7) 862327 < 2262480 :=
    Grid.triple hn ((show 9 ≤ 14 by decide).trans hn14) u159 rfl rfl rfl
      (by decide +kernel) u159_ok u159_common
  simpa only [Combine.Row.holds, Combine.Row.value, cut159, levels, Quad.pack, one_mul,
    zero_mul, min_self, Nat.add_zero] using h

private def u160 : Three.Data :=
  Gain.make 28 42 48 244721 173087 3552570 587 170356 8701 2260329 596251 820832 860858

private theorem u160_ok : u160.gained 3552570 1000000 100000000 := by decide +kernel

private theorem u160_common : u160.commonGain 3552570 := by
  intro k s hk hs
  exact OrdCarry.f237_14_21_24i1400 ((show 164966 ≤ u160.t by decide +kernel).trans hk) hs _ _ _

def cut160 : Combine.Row := ⟨⟨1,1,0,1⟩, ⟨596251,820832,0,860858⟩, 2260329⟩

theorem bound160 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut160.holds (levels n) := by
  have h : min (low 9 1000000 n 2) 596251 + min (low 9 1000000 n 3) 820832 +
      min (low 9 1000000 n 7) 860858 < 2260329 :=
    Grid.triple hn ((show 9 ≤ 14 by decide).trans hn14) u160 rfl rfl rfl
      (by decide +kernel) u160_ok u160_common
  simpa only [Combine.Row.holds, Combine.Row.value, cut160, levels, Quad.pack, one_mul,
    zero_mul, min_self, Nat.add_zero] using h

private def u161 : Three.Data :=
  Gain.make 28 42 48 244721 173087 3552570 589 169778 8739 2256049 594226 818045 857935

private theorem u161_ok : u161.gained 3552570 1000000 100000000 := by decide +kernel

private theorem u161_common : u161.commonGain 3552570 := by
  intro k s hk hs
  exact OrdCarry.f237_14_21_24i1400 ((show 164966 ≤ u161.t by decide +kernel).trans hk) hs _ _ _

def cut161 : Combine.Row := ⟨⟨1,1,0,1⟩, ⟨594226,818045,0,857935⟩, 2256049⟩

theorem bound161 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut161.holds (levels n) := by
  have h : min (low 9 1000000 n 2) 594226 + min (low 9 1000000 n 3) 818045 +
      min (low 9 1000000 n 7) 857935 < 2256049 :=
    Grid.triple hn ((show 9 ≤ 14 by decide).trans hn14) u161 rfl rfl rfl
      (by decide +kernel) u161_ok u161_common
  simpa only [Combine.Row.holds, Combine.Row.value, cut161, levels, Quad.pack, one_mul,
    zero_mul, min_self, Nat.add_zero] using h

private def u162 : Three.Data :=
  Gain.make 28 42 48 244721 173087 3552570 591 169203 8778 2251799 592215 815276 855031

private theorem u162_ok : u162.gained 3552570 1000000 100000000 := by decide +kernel

private theorem u162_common : u162.commonGain 3552570 := by
  intro k s hk hs
  exact OrdCarry.f237_14_21_24i1400 ((show 164966 ≤ u162.t by decide +kernel).trans hk) hs _ _ _

def cut162 : Combine.Row := ⟨⟨1,1,0,1⟩, ⟨592215,815276,0,855031⟩, 2251799⟩

theorem bound162 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut162.holds (levels n) := by
  have h : min (low 9 1000000 n 2) 592215 + min (low 9 1000000 n 3) 815276 +
      min (low 9 1000000 n 7) 855031 < 2251799 :=
    Grid.triple hn ((show 9 ≤ 14 by decide).trans hn14) u162 rfl rfl rfl
      (by decide +kernel) u162_ok u162_common
  simpa only [Combine.Row.holds, Combine.Row.value, cut162, levels, Quad.pack, one_mul,
    zero_mul, min_self, Nat.add_zero] using h

private def u163 : Three.Data :=
  Gain.make 28 42 48 244721 173087 3552570 593 168633 8816 2247577 590218 812527 852148

private theorem u163_ok : u163.gained 3552570 1000000 100000000 := by decide +kernel

private theorem u163_common : u163.commonGain 3552570 := by
  intro k s hk hs
  exact OrdCarry.f237_14_21_24i1400 ((show 164966 ≤ u163.t by decide +kernel).trans hk) hs _ _ _

def cut163 : Combine.Row := ⟨⟨1,1,0,1⟩, ⟨590218,812527,0,852148⟩, 2247577⟩

theorem bound163 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut163.holds (levels n) := by
  have h : min (low 9 1000000 n 2) 590218 + min (low 9 1000000 n 3) 812527 +
      min (low 9 1000000 n 7) 852148 < 2247577 :=
    Grid.triple hn ((show 9 ≤ 14 by decide).trans hn14) u163 rfl rfl rfl
      (by decide +kernel) u163_ok u163_common
  simpa only [Combine.Row.holds, Combine.Row.value, cut163, levels, Quad.pack, one_mul,
    zero_mul, min_self, Nat.add_zero] using h

private def u164 : Three.Data :=
  Gain.make 28 42 48 244721 173087 3552570 595 168066 8855 2243384 588234 809795 849283

private theorem u164_ok : u164.gained 3552570 1000000 100000000 := by decide +kernel

private theorem u164_common : u164.commonGain 3552570 := by
  intro k s hk hs
  exact OrdCarry.f237_14_21_24i1400 ((show 164966 ≤ u164.t by decide +kernel).trans hk) hs _ _ _

def cut164 : Combine.Row := ⟨⟨1,1,0,1⟩, ⟨588234,809795,0,849283⟩, 2243384⟩

theorem bound164 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut164.holds (levels n) := by
  have h : min (low 9 1000000 n 2) 588234 + min (low 9 1000000 n 3) 809795 +
      min (low 9 1000000 n 7) 849283 < 2243384 :=
    Grid.triple hn ((show 9 ≤ 14 by decide).trans hn14) u164 rfl rfl rfl
      (by decide +kernel) u164_ok u164_common
  simpa only [Combine.Row.holds, Combine.Row.value, cut164, levels, Quad.pack, one_mul,
    zero_mul, min_self, Nat.add_zero] using h

private def u165 : Three.Data :=
  Gain.make 28 42 48 244721 173087 3552570 597 167503 8893 2239218 586263 807083 846438

private theorem u165_ok : u165.gained 3552570 1000000 100000000 := by decide +kernel

private theorem u165_common : u165.commonGain 3552570 := by
  intro k s hk hs
  exact OrdCarry.f237_14_21_24i1400 ((show 164966 ≤ u165.t by decide +kernel).trans hk) hs _ _ _

def cut165 : Combine.Row := ⟨⟨1,1,0,1⟩, ⟨586263,807083,0,846438⟩, 2239218⟩

theorem bound165 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut165.holds (levels n) := by
  have h : min (low 9 1000000 n 2) 586263 + min (low 9 1000000 n 3) 807083 +
      min (low 9 1000000 n 7) 846438 < 2239218 :=
    Grid.triple hn ((show 9 ≤ 14 by decide).trans hn14) u165 rfl rfl rfl
      (by decide +kernel) u165_ok u165_common
  simpa only [Combine.Row.holds, Combine.Row.value, cut165, levels, Quad.pack, one_mul,
    zero_mul, min_self, Nat.add_zero] using h

private def u166 : Three.Data :=
  Gain.make 32 46 50 235392 179171 21163580 635 157479 10133 2268257 614172 818689 848838

private theorem u166_ok : u166.gained 21163580 1000000 100000000 := by decide +kernel

private theorem u166_common : u166.commonGain 21163580 := by
  intro k s hk hs
  exact OrdCarry.f237_16_23_25i1600 ((show 152077 ≤ u166.t by decide +kernel).trans hk) hs _ _ _

def cut166 : Combine.Row := ⟨⟨1,1,0,1⟩, ⟨614172,818689,0,848838⟩, 2268257⟩

theorem bound166 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut166.holds (levels n) := by
  have h : min (low 9 1000000 n 2) 614172 + min (low 9 1000000 n 3) 818689 +
      min (low 9 1000000 n 7) 848838 < 2268257 :=
    Grid.triple hn ((show 9 ≤ 14 by decide).trans hn14) u166 rfl rfl rfl
      (by decide +kernel) u166_ok u166_common
  simpa only [Combine.Row.holds, Combine.Row.value, cut166, levels, Quad.pack, one_mul,
    zero_mul, min_self, Nat.add_zero] using h

private def u167 : Three.Data :=
  Gain.make 32 46 50 235392 179171 21163580 637 156984 10175 2264275 612243 816118 846172

private theorem u167_ok : u167.gained 21163580 1000000 100000000 := by decide +kernel

private theorem u167_common : u167.commonGain 21163580 := by
  intro k s hk hs
  exact OrdCarry.f237_16_23_25i1600 ((show 152077 ≤ u167.t by decide +kernel).trans hk) hs _ _ _

def cut167 : Combine.Row := ⟨⟨1,1,0,1⟩, ⟨612243,816118,0,846172⟩, 2264275⟩

theorem bound167 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut167.holds (levels n) := by
  have h : min (low 9 1000000 n 2) 612243 + min (low 9 1000000 n 3) 816118 +
      min (low 9 1000000 n 7) 846172 < 2264275 :=
    Grid.triple hn ((show 9 ≤ 14 by decide).trans hn14) u167 rfl rfl rfl
      (by decide +kernel) u167_ok u167_common
  simpa only [Combine.Row.holds, Combine.Row.value, cut167, levels, Quad.pack, one_mul,
    zero_mul, min_self, Nat.add_zero] using h

private def u168 : Three.Data :=
  Gain.make 32 46 50 235392 179171 21163580 638 156738 10195 2262294 611284 814839 844846

private theorem u168_ok : u168.gained 21163580 1000000 100000000 := by decide +kernel

private theorem u168_common : u168.commonGain 21163580 := by
  intro k s hk hs
  exact OrdCarry.f237_16_23_25i1600 ((show 152077 ≤ u168.t by decide +kernel).trans hk) hs _ _ _

def cut168 : Combine.Row := ⟨⟨1,1,0,1⟩, ⟨611284,814839,0,844846⟩, 2262294⟩

theorem bound168 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut168.holds (levels n) := by
  have h : min (low 9 1000000 n 2) 611284 + min (low 9 1000000 n 3) 814839 +
      min (low 9 1000000 n 7) 844846 < 2262294 :=
    Grid.triple hn ((show 9 ≤ 14 by decide).trans hn14) u168 rfl rfl rfl
      (by decide +kernel) u168_ok u168_common
  simpa only [Combine.Row.holds, Combine.Row.value, cut168, levels, Quad.pack, one_mul,
    zero_mul, min_self, Nat.add_zero] using h

private def u169 : Three.Data :=
  Gain.make 32 46 50 235392 179171 21163580 640 156249 10237 2258349 609374 812293 842206

private theorem u169_ok : u169.gained 21163580 1000000 100000000 := by decide +kernel

private theorem u169_common : u169.commonGain 21163580 := by
  intro k s hk hs
  exact OrdCarry.f237_16_23_25i1600 ((show 152077 ≤ u169.t by decide +kernel).trans hk) hs _ _ _

def cut169 : Combine.Row := ⟨⟨1,1,0,1⟩, ⟨609374,812293,0,842206⟩, 2258349⟩

theorem bound169 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut169.holds (levels n) := by
  have h : min (low 9 1000000 n 2) 609374 + min (low 9 1000000 n 3) 812293 +
      min (low 9 1000000 n 7) 842206 < 2258349 :=
    Grid.triple hn ((show 9 ≤ 14 by decide).trans hn14) u169 rfl rfl rfl
      (by decide +kernel) u169_ok u169_common
  simpa only [Combine.Row.holds, Combine.Row.value, cut169, levels, Quad.pack, one_mul,
    zero_mul, min_self, Nat.add_zero] using h

private def u170 : Three.Data :=
  Gain.make 32 46 50 235392 179171 21163580 641 156005 10258 2256386 608423 811026 840892

private theorem u170_ok : u170.gained 21163580 1000000 100000000 := by decide +kernel

private theorem u170_common : u170.commonGain 21163580 := by
  intro k s hk hs
  exact OrdCarry.f237_16_23_25i1600 ((show 152077 ≤ u170.t by decide +kernel).trans hk) hs _ _ _

def cut170 : Combine.Row := ⟨⟨1,1,0,1⟩, ⟨608423,811026,0,840892⟩, 2256386⟩

theorem bound170 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut170.holds (levels n) := by
  have h : min (low 9 1000000 n 2) 608423 + min (low 9 1000000 n 3) 811026 +
      min (low 9 1000000 n 7) 840892 < 2256386 :=
    Grid.triple hn ((show 9 ≤ 14 by decide).trans hn14) u170 rfl rfl rfl
      (by decide +kernel) u170_ok u170_common
  simpa only [Combine.Row.holds, Combine.Row.value, cut170, levels, Quad.pack, one_mul,
    zero_mul, min_self, Nat.add_zero] using h

private def u171 : Three.Data :=
  Gain.make 32 46 50 235392 179171 21163580 642 155762 10279 2254429 607475 809762 839582

private theorem u171_ok : u171.gained 21163580 1000000 100000000 := by decide +kernel

private theorem u171_common : u171.commonGain 21163580 := by
  intro k s hk hs
  exact OrdCarry.f237_16_23_25i1600 ((show 152077 ≤ u171.t by decide +kernel).trans hk) hs _ _ _

def cut171 : Combine.Row := ⟨⟨1,1,0,1⟩, ⟨607475,809762,0,839582⟩, 2254429⟩

theorem bound171 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut171.holds (levels n) := by
  have h : min (low 9 1000000 n 2) 607475 + min (low 9 1000000 n 3) 809762 +
      min (low 9 1000000 n 7) 839582 < 2254429 :=
    Grid.triple hn ((show 9 ≤ 14 by decide).trans hn14) u171 rfl rfl rfl
      (by decide +kernel) u171_ok u171_common
  simpa only [Combine.Row.holds, Combine.Row.value, cut171, levels, Quad.pack, one_mul,
    zero_mul, min_self, Nat.add_zero] using h

end Erdos699.Peaks.Eight.Ord6210.Triples
