module

public import Erdos699.EightEarlyGridBounds
public import Erdos699.EightCarry11_24_33
public import Erdos699.EightCarry12_18_25
public import Erdos699.EightCarry12_24_35
public import Erdos699.EightCarry14_21_29
public import Erdos699.EightCarry14_22_28

/-!
# Truncated estimates from the three prime powers in 81 = 32 + 49
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Grid.StrongerSixthA
open Slots Nine Fourteen

set_option exponentiation.threshold 1000000000
set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

private def a0 : Three.Data :=
  Gain.make 48 72 100 254484 155792 965975180 1097 91156 29112 2277034 546945 855330 880337

private theorem a0_ok : a0.gained 965975180 1000000 100000000 := by decide +kernel

private theorem a0_common : a0.commonGain 965975180 := by
  intro k s hk hs
  exact NewCarry.f12_18_25 ((show 81895 ≤ a0.t by decide +kernel).trans hk) hs _ _ _

theorem cut0 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 546945 855330 880337 2277034).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a0 rfl rfl rfl (by decide +kernel) a0_ok a0_common

private def a1 : Three.Data :=
  Gain.make 48 72 100 254484 155792 965975180 1101 90825 29256 2272395 544958 852223 877139

private theorem a1_ok : a1.gained 965975180 1000000 100000000 := by decide +kernel

private theorem a1_common : a1.commonGain 965975180 := by
  intro k s hk hs
  exact NewCarry.f12_18_25 ((show 81895 ≤ a1.t by decide +kernel).trans hk) hs _ _ _

theorem cut1 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 544958 852223 877139 2272395).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a1 rfl rfl rfl (by decide +kernel) a1_ok a1_common

private def a2 : Three.Data :=
  Gain.make 48 72 100 254484 155792 965975180 1102 90743 29292 2271240 544463 851449 876343

private theorem a2_ok : a2.gained 965975180 1000000 100000000 := by decide +kernel

private theorem a2_common : a2.commonGain 965975180 := by
  intro k s hk hs
  exact NewCarry.f12_18_25 ((show 81895 ≤ a2.t by decide +kernel).trans hk) hs _ _ _

theorem cut2 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 544463 851449 876343 2271240).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a2 rfl rfl rfl (by decide +kernel) a2_ok a2_common

private def a3 : Three.Data :=
  Gain.make 48 72 100 254484 155792 965975180 1103 90660 29328 2270087 543969 850677 875548

private theorem a3_ok : a3.gained 965975180 1000000 100000000 := by decide +kernel

private theorem a3_common : a3.commonGain 965975180 := by
  intro k s hk hs
  exact NewCarry.f12_18_25 ((show 81895 ≤ a3.t by decide +kernel).trans hk) hs _ _ _

theorem cut3 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 543969 850677 875548 2270087).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a3 rfl rfl rfl (by decide +kernel) a3_ok a3_common

private def a4 : Three.Data :=
  Gain.make 56 84 116 254166 156253 37241462536 1280 78124 39228 2272847 546874 851917 877298

private theorem a4_ok : a4.gained 37241462536 1000000 100000000 := by decide +kernel

private theorem a4_common : a4.commonGain 37241462536 := by
  intro k s hk hs
  exact NewCarry.f14_21_29 ((show 70377 ≤ a4.t by decide +kernel).trans hk) hs _ _ _

theorem cut4 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 546874 851917 877298 2272847).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a4 rfl rfl rfl (by decide +kernel) a4_ok a4_common

private def a5 : Three.Data :=
  Gain.make 56 84 116 254166 156253 37241462536 1281 78063 39270 2271854 546447 851252 876613

private theorem a5_ok : a5.gained 37241462536 1000000 100000000 := by decide +kernel

private theorem a5_common : a5.commonGain 37241462536 := by
  intro k s hk hs
  exact NewCarry.f14_21_29 ((show 70377 ≤ a5.t by decide +kernel).trans hk) hs _ _ _

theorem cut5 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 546447 851252 876613 2271854).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a5 rfl rfl rfl (by decide +kernel) a5_ok a5_common

private def a6 : Three.Data :=
  Gain.make 56 84 116 254166 156253 37241462536 1282 78002 39312 2270862 546020 850588 875929

private theorem a6_ok : a6.gained 37241462536 1000000 100000000 := by decide +kernel

private theorem a6_common : a6.commonGain 37241462536 := by
  intro k s hk hs
  exact NewCarry.f14_21_29 ((show 70377 ≤ a6.t by decide +kernel).trans hk) hs _ _ _

theorem cut6 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 546020 850588 875929 2270862).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a6 rfl rfl rfl (by decide +kernel) a6_ok a6_common

private def a7 : Three.Data :=
  Gain.make 56 84 116 254166 156253 37241462536 1283 77941 39354 2269871 545595 849925 875247

private theorem a7_ok : a7.gained 37241462536 1000000 100000000 := by decide +kernel

private theorem a7_common : a7.commonGain 37241462536 := by
  intro k s hk hs
  exact NewCarry.f14_21_29 ((show 70377 ≤ a7.t by decide +kernel).trans hk) hs _ _ _

theorem cut7 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 545595 849925 875247 2269871).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a7 rfl rfl rfl (by decide +kernel) a7_ok a7_common

private def a8 : Three.Data :=
  Gain.make 48 96 140 320480 147907 11651433 1371 72938 46311 2344643 525163 869359 966500

private theorem a8_ok : a8.gained 11651433 1000000 100000000 := by decide +kernel

private theorem a8_common : a8.commonGain 11651433 := by
  intro k s hk hs
  exact NewCarry.f12_24_35 ((show 62872 ≤ a8.t by decide +kernel).trans hk) hs _ _ _

theorem cut8 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 525163 869359 966500 2344643).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a8 rfl rfl rfl (by decide +kernel) a8_ok a8_common

private def a9 : Three.Data :=
  Gain.make 48 96 140 320480 147907 11651433 1372 72885 46357 2343663 524780 868725 965795

private theorem a9_ok : a9.gained 11651433 1000000 100000000 := by decide +kernel

private theorem a9_common : a9.commonGain 11651433 := by
  intro k s hk hs
  exact NewCarry.f12_24_35 ((show 62872 ≤ a9.t by decide +kernel).trans hk) hs _ _ _

theorem cut9 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 524780 868725 965795 2343663).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a9 rfl rfl rfl (by decide +kernel) a9_ok a9_common

private def a10 : Three.Data :=
  Gain.make 48 96 140 320480 147907 11651433 1373 72832 46403 2342684 524398 868093 965092

private theorem a10_ok : a10.gained 11651433 1000000 100000000 := by decide +kernel

private theorem a10_common : a10.commonGain 11651433 := by
  intro k s hk hs
  exact NewCarry.f12_24_35 ((show 62872 ≤ a10.t by decide +kernel).trans hk) hs _ _ _

theorem cut10 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 524398 868093 965092 2342684).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a10 rfl rfl rfl (by decide +kernel) a10_ok a10_common

private def a11 : Three.Data :=
  Gain.make 48 96 140 320480 147907 11651433 1374 72779 46449 2341707 524016 867461 964389

private theorem a11_ok : a11.gained 11651433 1000000 100000000 := by decide +kernel

private theorem a11_common : a11.commonGain 11651433 := by
  intro k s hk hs
  exact NewCarry.f12_24_35 ((show 62872 ≤ a11.t by decide +kernel).trans hk) hs _ _ _

theorem cut11 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 524016 867461 964389 2341707).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a11 rfl rfl rfl (by decide +kernel) a11_ok a11_common

private def a12 : Three.Data :=
  Gain.make 48 96 140 320480 147907 11651433 1377 72620 46587 2338784 522874 865571 962288

private theorem a12_ok : a12.gained 11651433 1000000 100000000 := by decide +kernel

private theorem a12_common : a12.commonGain 11651433 := by
  intro k s hk hs
  exact NewCarry.f12_24_35 ((show 62872 ≤ a12.t by decide +kernel).trans hk) hs _ _ _

theorem cut12 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 522874 865571 962288 2338784).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a12 rfl rfl rfl (by decide +kernel) a12_ok a12_common

private def a13 : Three.Data :=
  Gain.make 48 96 140 320480 147907 11651433 1378 72567 46633 2337813 522495 864943 961590

private theorem a13_ok : a13.gained 11651433 1000000 100000000 := by decide +kernel

private theorem a13_common : a13.commonGain 11651433 := by
  intro k s hk hs
  exact NewCarry.f12_24_35 ((show 62872 ≤ a13.t by decide +kernel).trans hk) hs _ _ _

theorem cut13 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 522495 864943 961590 2337813).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a13 rfl rfl rfl (by decide +kernel) a13_ok a13_common

private def a14 : Three.Data :=
  Gain.make 48 96 140 320480 147907 11651433 1390 71941 47186 2326263 517984 857476 953288

private theorem a14_ok : a14.gained 11651433 1000000 100000000 := by decide +kernel

private theorem a14_common : a14.commonGain 11651433 := by
  intro k s hk hs
  exact NewCarry.f12_24_35 ((show 62872 ≤ a14.t by decide +kernel).trans hk) hs _ _ _

theorem cut14 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 517984 857476 953288 2326263).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a14 rfl rfl rfl (by decide +kernel) a14_ok a14_common

private def a15 : Three.Data :=
  Gain.make 48 96 140 320480 147907 11651433 1393 71786 47325 2323407 516869 855629 951235

private theorem a15_ok : a15.gained 11651433 1000000 100000000 := by decide +kernel

private theorem a15_common : a15.commonGain 11651433 := by
  intro k s hk hs
  exact NewCarry.f12_24_35 ((show 62872 ≤ a15.t by decide +kernel).trans hk) hs _ _ _

theorem cut15 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 516869 855629 951235 2323407).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a15 rfl rfl rfl (by decide +kernel) a15_ok a15_common

private def a16 : Three.Data :=
  Gain.make 44 96 132 338373 151124 64458124 1302 76803 42030 2352496 537633 856999 983221

private theorem a16_ok : a16.gained 64458124 1000000 100000000 := by decide +kernel

private theorem a16_common : a16.commonGain 64458124 := by
  intro k s hk hs
  exact NewCarry.f11_24_33 ((show 65646 ≤ a16.t by decide +kernel).trans hk) hs _ _ _

theorem cut16 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 537633 856999 983221 2352496).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a16 rfl rfl rfl (by decide +kernel) a16_ok a16_common

private def a17 : Three.Data :=
  Gain.make 44 96 132 338373 151124 64458124 1311 76276 42423 2343212 533942 851116 976471

private theorem a17_ok : a17.gained 64458124 1000000 100000000 := by decide +kernel

private theorem a17_common : a17.commonGain 64458124 := by
  intro k s hk hs
  exact NewCarry.f11_24_33 ((show 65646 ≤ a17.t by decide +kernel).trans hk) hs _ _ _

theorem cut17 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 533942 851116 976471 2343212).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a17 rfl rfl rfl (by decide +kernel) a17_ok a17_common

private def a18 : Three.Data :=
  Gain.make 44 96 132 338373 151124 64458124 1326 75413 43083 2328018 527902 841488 965425

private theorem a18_ok : a18.gained 64458124 1000000 100000000 := by decide +kernel

private theorem a18_common : a18.commonGain 64458124 := by
  intro k s hk hs
  exact NewCarry.f11_24_33 ((show 65646 ≤ a18.t by decide +kernel).trans hk) hs _ _ _

theorem cut18 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 527902 841488 965425 2328018).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a18 rfl rfl rfl (by decide +kernel) a18_ok a18_common

private def a19 : Three.Data :=
  Gain.make 44 96 132 338373 151124 64458124 1328 75300 43171 2326018 527107 840221 963971

private theorem a19_ok : a19.gained 64458124 1000000 100000000 := by decide +kernel

private theorem a19_common : a19.commonGain 64458124 := by
  intro k s hk hs
  exact NewCarry.f11_24_33 ((show 65646 ≤ a19.t by decide +kernel).trans hk) hs _ _ _

theorem cut19 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 527107 840221 963971 2326018).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a19 rfl rfl rfl (by decide +kernel) a19_ok a19_common

private def a20 : Three.Data :=
  Gain.make 28 44 56 258436 162218 3551277 622 160770 9888 2298767 578777 856185 902686

private theorem a20_ok : a20.gained 3551277 1000000 100000000 := by decide +kernel

private theorem a20_common : a20.commonGain 3551277 := by
  intro k s hk hs
  exact NewCarry.f14_22_28 ((show 139503 ≤ a20.t by decide +kernel).trans hk) hs _ _ _

theorem cut20 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 578777 856185 902686 2298767).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a20 rfl rfl rfl (by decide +kernel) a20_ok a20_common

private def a21 : Three.Data :=
  Gain.make 28 44 56 258436 162218 3551277 626 159743 9971 2290468 575078 850714 896918

private theorem a21_ok : a21.gained 3551277 1000000 100000000 := by decide +kernel

private theorem a21_common : a21.commonGain 3551277 := by
  intro k s hk hs
  exact NewCarry.f14_22_28 ((show 139503 ≤ a21.t by decide +kernel).trans hk) hs _ _ _

theorem cut21 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 575078 850714 896918 2290468).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a21 rfl rfl rfl (by decide +kernel) a21_ok a21_common

private def a22 : Three.Data :=
  Gain.make 28 44 56 258436 162218 3551277 631 158477 10074 2280243 570521 843973 889811

private theorem a22_ok : a22.gained 3551277 1000000 100000000 := by decide +kernel

private theorem a22_common : a22.commonGain 3551277 := by
  intro k s hk hs
  exact NewCarry.f14_22_28 ((show 139503 ≤ a22.t by decide +kernel).trans hk) hs _ _ _

theorem cut22 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 570521 843973 889811 2280243).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a22 rfl rfl rfl (by decide +kernel) a22_ok a22_common

private def a23 : Three.Data :=
  Gain.make 28 44 56 258436 162218 3551277 632 158226 10095 2278217 569619 842638 888403

private theorem a23_ok : a23.gained 3551277 1000000 100000000 := by decide +kernel

private theorem a23_common : a23.commonGain 3551277 := by
  intro k s hk hs
  exact NewCarry.f14_22_28 ((show 139503 ≤ a23.t by decide +kernel).trans hk) hs _ _ _

theorem cut23 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 569619 842638 888403 2278217).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a23 rfl rfl rfl (by decide +kernel) a23_ok a23_common

def rows : List Cut := [
  ⟨546945,855330,880337,2277034⟩,
  ⟨544958,852223,877139,2272395⟩,
  ⟨544463,851449,876343,2271240⟩,
  ⟨543969,850677,875548,2270087⟩,
  ⟨546874,851917,877298,2272847⟩,
  ⟨546447,851252,876613,2271854⟩,
  ⟨546020,850588,875929,2270862⟩,
  ⟨545595,849925,875247,2269871⟩,
  ⟨525163,869359,966500,2344643⟩,
  ⟨524780,868725,965795,2343663⟩,
  ⟨524398,868093,965092,2342684⟩,
  ⟨524016,867461,964389,2341707⟩,
  ⟨522874,865571,962288,2338784⟩,
  ⟨522495,864943,961590,2337813⟩,
  ⟨517984,857476,953288,2326263⟩,
  ⟨516869,855629,951235,2323407⟩,
  ⟨537633,856999,983221,2352496⟩,
  ⟨533942,851116,976471,2343212⟩,
  ⟨527902,841488,965425,2328018⟩,
  ⟨527107,840221,963971,2326018⟩,
  ⟨578777,856185,902686,2298767⟩,
  ⟨575078,850714,896918,2290468⟩,
  ⟨570521,843973,889811,2280243⟩,
  ⟨569619,842638,888403,2278217⟩]

theorem valid {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    Valid rows (levels n).a (levels n).b (levels n).d := by
  unfold Valid rows
  exact List.forall_mem_cons.mpr ⟨cut0 hn hn9,
    List.forall_mem_cons.mpr ⟨cut1 hn hn9,
    List.forall_mem_cons.mpr ⟨cut2 hn hn9,
    List.forall_mem_cons.mpr ⟨cut3 hn hn9,
    List.forall_mem_cons.mpr ⟨cut4 hn hn9,
    List.forall_mem_cons.mpr ⟨cut5 hn hn9,
    List.forall_mem_cons.mpr ⟨cut6 hn hn9,
    List.forall_mem_cons.mpr ⟨cut7 hn hn9,
    List.forall_mem_cons.mpr ⟨cut8 hn hn9,
    List.forall_mem_cons.mpr ⟨cut9 hn hn9,
    List.forall_mem_cons.mpr ⟨cut10 hn hn9,
    List.forall_mem_cons.mpr ⟨cut11 hn hn9,
    List.forall_mem_cons.mpr ⟨cut12 hn hn9,
    List.forall_mem_cons.mpr ⟨cut13 hn hn9,
    List.forall_mem_cons.mpr ⟨cut14 hn hn9,
    List.forall_mem_cons.mpr ⟨cut15 hn hn9,
    List.forall_mem_cons.mpr ⟨cut16 hn hn9,
    List.forall_mem_cons.mpr ⟨cut17 hn hn9,
    List.forall_mem_cons.mpr ⟨cut18 hn hn9,
    List.forall_mem_cons.mpr ⟨cut19 hn hn9,
    List.forall_mem_cons.mpr ⟨cut20 hn hn9,
    List.forall_mem_cons.mpr ⟨cut21 hn hn9,
    List.forall_mem_cons.mpr ⟨cut22 hn hn9,
    List.forall_mem_cons.mpr ⟨cut23 hn hn9,
    by simp⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

end Erdos699.Peaks.Eight.Grid.StrongerSixthA
