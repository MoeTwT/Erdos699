module

public import Erdos699.EightEarlyGrid131818
public import Erdos699.EightEarlyGrid689
public import Erdos699.EightEarlyWeighted
public import Erdos699.NineGcd12_13_26
public import Erdos699.NineHeightGcd1_2_2
public import Erdos699.NineTailGcd10_15_21
public import Erdos699.NineTailGcd4_6_9

/-!
# Truncated estimates for 2, 3 and 7
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Grid.LastSix
open Slots Nine Fourteen

set_option exponentiation.threshold 1000000000
set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

private def a0 : Three.Data :=
  Gain.make 33 42 63 230069 152750 1284089 690 144926 11874 2269549 543477 882066 854412

private theorem a0_ok : a0.gained 1284089 1000000 100000000 := by decide +kernel

private theorem a0_common : a0.commonGain 1284089 := by
  intro k s hk hs
  exact Fourteen.Factors.gain111421 ((show 36231 ≤ a0.t by decide +kernel).trans hk)
    hs _ _ _

private def a1 : Three.Data :=
  Gain.make 39 54 54 226287 189318 292456178154 733 136424 13244 2254801 634378 804373 827269

private theorem a1_ok : a1.gained 292456178154 1000000 100000000 := by decide +kernel

private theorem a1_common : a1.commonGain 292456178154 := by
  intro k s hk hs
  exact Fourteen.Factors.grid131818 ((show 57142 ≤ a1.t by decide +kernel).trans hk)
    hs _ _ _

private def a2 : Three.Data :=
  Gain.make 33 42 63 230069 152750 1284089 656 152438 11118 2335347 571645 927782 898695

private theorem a2_ok : a2.gained 1284089 1000000 100000000 := by decide +kernel

private theorem a2_common : a2.commonGain 1284089 := by
  intro k s hk hs
  exact Fourteen.Factors.gain111421 ((show 36231 ≤ a2.t by decide +kernel).trans hk)
    hs _ _ _

private def a3 : Three.Data :=
  Gain.make 33 54 54 254371 184893 41914731194 705 141842 12230 2241349 617020 782364 860125

private theorem a3_ok : a3.gained 41914731194 1000000 100000000 := by decide +kernel

private theorem a3_common : a3.commonGain 41914731194 := by
  intro k s hk hs
  exact Fourteen.Factors.gain111818 ((show 59574 ≤ a3.t by decide +kernel).trans hk)
    hs _ _ _

private def a4 : Erdos699.Seven.JointPade.Pair :=
  ⟨⟨8,7,1,47,94,94,1000,37542,16271,
   162135381400718903381591557474511618260401313198592331493886275740134284616533210770680096674,
   8890902580020454365469183963410720725423970700082151217599851836134575786392063875662007989927920091274746189782549957038247310165581175034083683719435175806976613966937259585604525222169604583001804711006797516256766096047694754955054916370967113368371089608229,
   54836288666923379925322831650846387049374161747334247454610500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   1889705750861,177348,40643425289513009152,
   218794667452757664915258292337214939988475694423196841107167951014044588645514528535306190765392769871549583513285004004867461882320445570636571462950684485396013098179586232273032516240064398189784627102944966390902998433772936333462404248668,
   4906,1427730⟩,
   ⟨2,3,750184⟩, ⟨7,1,702011⟩⟩

private theorem a4_ok : a4.numeric 1000000 100000000 := by decide +kernel

private theorem a4_common : a4.seed.common :=
  common_from a4.seed HeightFactors.f1_2_2 (by decide +kernel)

private def a5 : Three.Data :=
  Gain.make 33 42 63 230069 152750 1284089 694 144091 11964 2262231 540344 876982 849487

private theorem a5_ok : a5.gained 1284089 1000000 100000000 := by decide +kernel

private theorem a5_common : a5.commonGain 1284089 := by
  intro k s hk hs
  exact Fourteen.Factors.gain111421 ((show 36231 ≤ a5.t by decide +kernel).trans hk)
    hs _ _ _

private def a6 : Erdos699.Seven.JointPade.Pair :=
  ⟨⟨9,8,1,52,78,117,1000,39936,15194,
   19055573523968782870453553405245815762597843013755436900865657484721453813424741571833910050112800727161,
   390399393017125353483404525310586491156394957783977145972772749703051414837182884632902490651481728291396278685172287514400638159120707149155162452033623015706717118366475922467254135953532756050474606092965400125366269876830884117785432885505610203355978124197947621437678755943771468968,
   20487412355070247797365223002864772544570037331808322781348100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   1769258090496,163326,7808133512,
   50009158837953221334073163011691647625190979930885169327045569607058225210327320540315064223251207131766575766001066811676208950562319739186344999065891997262764018167316399238333106002862621132905648501672290564695456759756287323074656974436222985527248499743635018929476522507,
   6063,1506694⟩,
   ⟨3,2,874969⟩, ⟨2,3,636974⟩⟩

private theorem a6_ok : a6.numeric 1000000 100000000 := by decide +kernel

private theorem a6_common : a6.seed.common :=
  common_from a6.seed TailFactors.f4_6_9 (by decide +kernel)

private def a7 : Erdos699.Seven.JointPade.Pair :=
  ⟨⟨8,7,1,60,126,90,1000,34924,19616,
   36867560164047840077836257443258568186532316704328500415027512285777898072600308530745238454965488746592988574348761,
   3617480397656493008873627858366675028951312791203783888625254489701013520108994540394441929725378631070449007767067458868490199870979962071814599691151860811334582253724480720723829076015595105165255008753132238284695034188825433473681892051400612867264913548179133381591762157436728472827259525623122055,
   98120959806808115224503283479371350679372630968092141315021600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   1521296644323,160129,1396063666748,
   2591745744858077578238325482059370289121797192365290611867763215838118599494507070409000037204655659429587623654026432850941504430999033453545035514697159545592331646497371079364489694150783599560576105938630647492192720439899941576844134915348901490083634685337796947841580659699296025189246,
   6476,1550151⟩,
   ⟨2,3,720582⟩, ⟨7,1,836144⟩⟩

private theorem a7_ok : a7.numeric 1000000 100000000 := by decide +kernel

private theorem a7_common : a7.seed.common :=
  common_from a7.seed TailFactors.f10_21_15 (by decide +kernel)

private def a8 : Three.Data :=
  Gain.make 33 42 63 230069 152750 1284089 689 145136 11851 2271391 544266 883346 855652

private theorem a8_ok : a8.gained 1284089 1000000 100000000 := by decide +kernel

private theorem a8_common : a8.commonGain 1284089 := by
  intro k s hk hs
  exact Fourteen.Factors.gain111421 ((show 36231 ≤ a8.t by decide +kernel).trans hk)
    hs _ _ _

private def a9 : Three.Data :=
  Gain.make 33 42 63 230069 152750 1284089 688 145347 11829 2273239 545057 884630 856896

private theorem a9_ok : a9.gained 1284089 1000000 100000000 := by decide +kernel

private theorem a9_common : a9.commonGain 1284089 := by
  intro k s hk hs
  exact Fourteen.Factors.gain111421 ((show 36231 ≤ a9.t by decide +kernel).trans hk)
    hs _ _ _

private def a10 : Three.Data :=
  Gain.make 33 48 60 243522 165337 1350636 698 143265 12177 2275293 580228 844707 868751

private theorem a10_ok : a10.gained 1350636 1000000 100000000 := by decide +kernel

private theorem a10_common : a10.commonGain 1350636 := by
  intro k s hk hs
  exact Fourteen.Factors.gain111620 ((show 35460 ≤ a10.t by decide +kernel).trans hk)
    hs _ _ _

private def a11 : Three.Data :=
  Gain.make 24 42 48 273780 169890 6101155 530 188678 7481 2347367 622640 861262 953441

private theorem a11_ok : a11.gained 6101155 1000000 100000000 := by decide +kernel

private theorem a11_common : a11.commonGain 6101155 := by
  intro k s hk hs
  exact Fourteen.Factors.gain478 ((show 73684 ≤ a11.t by decide +kernel).trans hk)
    hs _ _ _

private def a12 : Three.Data :=
  Gain.make 24 42 48 273780 169890 6101155 542 184500 7695 2317537 608855 842194 932331

private theorem a12_ok : a12.gained 6101155 1000000 100000000 := by decide +kernel

private theorem a12_common : a12.commonGain 6101155 := by
  intro k s hk hs
  exact Fourteen.Factors.gain478 ((show 73684 ≤ a12.t by decide +kernel).trans hk)
    hs _ _ _

private def a13 : Three.Data :=
  Gain.make 33 54 54 254371 184893 41914731194 664 150601 11310 2317997 655119 830673 913235

private theorem a13_ok : a13.gained 41914731194 1000000 100000000 := by decide +kernel

private theorem a13_common : a13.commonGain 41914731194 := by
  intro k s hk hs
  exact Fourteen.Factors.gain111818 ((show 59574 ≤ a13.t by decide +kernel).trans hk)
    hs _ _ _

private def a14 : Three.Data :=
  Gain.make 30 30 50 199755 149653 4625864 548 182480 7639 2261693 547444 925525 819665

private theorem a14_ok : a14.gained 4625864 1000000 100000000 := by decide +kernel

private theorem a14_common : a14.commonGain 4625864 := by
  intro k s hk hs
  exact Fourteen.Factors.gain335 ((show 45454 ≤ a14.t by decide +kernel).trans hk)
    hs _ _ _

private def a15 : Three.Data :=
  Gain.make 33 42 63 230069 152750 1284089 650 153845 10988 2347673 576922 936347 906991

private theorem a15_ok : a15.gained 1284089 1000000 100000000 := by decide +kernel

private theorem a15_common : a15.commonGain 1284089 := by
  intro k s hk hs
  exact Fourteen.Factors.gain111421 ((show 36231 ≤ a15.t by decide +kernel).trans hk)
    hs _ _ _

private def a16 : Three.Data :=
  Gain.make 33 42 63 230069 152750 1284089 662 151056 11250 2323244 566464 919374 890550

private theorem a16_ok : a16.gained 1284089 1000000 100000000 := by decide +kernel

private theorem a16_common : a16.commonGain 1284089 := by
  intro k s hk hs
  exact Fourteen.Factors.gain111421 ((show 36231 ≤ a16.t by decide +kernel).trans hk)
    hs _ _ _

private def a17 : Three.Data :=
  Gain.make 33 42 63 230069 152750 1284089 696 143677 12010 2258604 538792 874462 847046

private theorem a17_ok : a17.gained 1284089 1000000 100000000 := by decide +kernel

private theorem a17_common : a17.commonGain 1284089 := by
  intro k s hk hs
  exact Fourteen.Factors.gain111421 ((show 36231 ≤ a17.t by decide +kernel).trans hk)
    hs _ _ _

private def a18 : Three.Data :=
  Gain.make 33 48 60 243522 165337 1350636 681 146841 11791 2307128 594712 865794 890438

private theorem a18_ok : a18.gained 1350636 1000000 100000000 := by decide +kernel

private theorem a18_common : a18.commonGain 1350636 := by
  intro k s hk hs
  exact Fourteen.Factors.gain111620 ((show 35460 ≤ a18.t by decide +kernel).trans hk)
    hs _ _ _

private def a19 : Three.Data :=
  Gain.make 39 54 54 226287 189318 292456178154 737 135684 13340 2247991 630935 800008 822779

private theorem a19_ok : a19.gained 292456178154 1000000 100000000 := by decide +kernel

private theorem a19_common : a19.commonGain 292456178154 := by
  intro k s hk hs
  exact Fourteen.Factors.grid131818 ((show 57142 ≤ a19.t by decide +kernel).trans hk)
    hs _ _ _

private def a20 : Three.Data :=
  Gain.make 30 30 50 199755 149653 4625864 522 191569 7181 2324535 574711 971624 860491

private theorem a20_ok : a20.gained 4625864 1000000 100000000 := by decide +kernel

private theorem a20_common : a20.commonGain 4625864 := by
  intro k s hk hs
  exact Fourteen.Factors.gain335 ((show 45454 ≤ a20.t by decide +kernel).trans hk)
    hs _ _ _

private def a21 : Three.Data :=
  Gain.make 24 42 48 273780 169890 6101155 559 178889 8004 2277469 590338 816581 903978

private theorem a21_ok : a21.gained 6101155 1000000 100000000 := by decide +kernel

private theorem a21_common : a21.commonGain 6101155 := by
  intro k s hk hs
  exact Fourteen.Factors.gain478 ((show 73684 ≤ a21.t by decide +kernel).trans hk)
    hs _ _ _

private def a22 : Erdos699.Seven.JointPade.Pair :=
  ⟨⟨8,7,1,36,39,78,1000,31207,12172,
   25943134279050620425721982734525668032016871555013561115964530617265,
   328540808519132620869113559456048493215523204456809534021484002359410996949979778820964765678809476007961218452162650360661086869303000618752491099119612178489428703823,
   4337654947569582244247729839243006599027811103736242181243410000000000000000000000000000000000000000000000,
   1085420529527,284965,8569094,
   13132352703913150071470107284521299215973854087736787753347102624774552856386040623453779217848945905235580487835515195948775173898197405700065841266299564458039554707,
   2178,1572542⟩,
   ⟨2,3,974582⟩, ⟨7,1,599999⟩⟩

private theorem a22_ok : a22.numeric 1000000 100000000 := by decide +kernel

private theorem a22_common : a22.seed.common :=
  common_from a22.seed Factors.f12_13_26 (by decide +kernel)

def extraA : List Cut := [
  ⟨543477,882066,854412,2269549⟩,
  ⟨634378,804373,827269,2254801⟩,
  ⟨571645,927782,898695,2335347⟩,
  ⟨617020,782364,860125,2241349⟩,
  ⟨750184,0,702011,1427730⟩,
  ⟨540344,876982,849487,2262231⟩,
  ⟨636974,874969,0,1506694⟩,
  ⟨720582,0,836144,1550151⟩,
  ⟨544266,883346,855652,2271391⟩,
  ⟨545057,884630,856896,2273239⟩,
  ⟨580228,844707,868751,2275293⟩,
  ⟨622640,861262,953441,2347367⟩,
  ⟨608855,842194,932331,2317537⟩,
  ⟨655119,830673,913235,2317997⟩,
  ⟨547444,925525,819665,2261693⟩,
  ⟨576922,936347,906991,2347673⟩,
  ⟨566464,919374,890550,2323244⟩,
  ⟨538792,874462,847046,2258604⟩,
  ⟨594712,865794,890438,2307128⟩,
  ⟨630935,800008,822779,2247991⟩,
  ⟨574711,971624,860491,2324535⟩,
  ⟨590338,816581,903978,2277469⟩,
  ⟨974582,0,599999,1572542⟩]

theorem validExtraA {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    Valid extraA (levels n).a (levels n).b (levels n).d := by
  have hn9 := (show 9 ≤ 14 by decide).trans hn14
  unfold Valid extraA
  refine List.forall_mem_cons.mpr ⟨?_,
    List.forall_mem_cons.mpr ⟨?_,
    List.forall_mem_cons.mpr ⟨?_,
    List.forall_mem_cons.mpr ⟨?_,
    List.forall_mem_cons.mpr ⟨?_,
    List.forall_mem_cons.mpr ⟨?_,
    List.forall_mem_cons.mpr ⟨?_,
    List.forall_mem_cons.mpr ⟨?_,
    List.forall_mem_cons.mpr ⟨?_,
    List.forall_mem_cons.mpr ⟨?_,
    List.forall_mem_cons.mpr ⟨?_,
    List.forall_mem_cons.mpr ⟨?_,
    List.forall_mem_cons.mpr ⟨?_,
    List.forall_mem_cons.mpr ⟨?_,
    List.forall_mem_cons.mpr ⟨?_,
    List.forall_mem_cons.mpr ⟨?_,
    List.forall_mem_cons.mpr ⟨?_,
    List.forall_mem_cons.mpr ⟨?_,
    List.forall_mem_cons.mpr ⟨?_,
    List.forall_mem_cons.mpr ⟨?_,
    List.forall_mem_cons.mpr ⟨?_,
    List.forall_mem_cons.mpr ⟨?_,
    List.forall_mem_cons.mpr ⟨?_,
    by simp⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  · exact triple hn hn9 a0 rfl rfl rfl (by decide +kernel) a0_ok a0_common
  · exact triple hn hn9 a1 rfl rfl rfl (by decide +kernel) a1_ok a1_common
  · exact triple hn hn9 a2 rfl rfl rfl (by decide +kernel) a2_ok a2_common
  · exact triple hn hn9 a3 rfl rfl rfl (by decide +kernel) a3_ok a3_common
  · change min (low 9 1000000 n 2) 750184 + min (low 9 1000000 n 3) 0 +
        min (low 9 1000000 n 7) 702011 < 1427730
    rw [Nat.min_zero, Nat.add_zero]
    exact pair hn hn9 a4 a4_ok a4_common
  · exact triple hn hn9 a5 rfl rfl rfl (by decide +kernel) a5_ok a5_common
  · change min (low 9 1000000 n 2) 636974 + min (low 9 1000000 n 3) 874969 +
        min (low 9 1000000 n 7) 0 < 1506694
    rw [Nat.min_zero, Nat.add_zero, Nat.add_comm]
    exact pair hn hn9 a6 a6_ok a6_common
  · change min (low 9 1000000 n 2) 720582 + min (low 9 1000000 n 3) 0 +
        min (low 9 1000000 n 7) 836144 < 1550151
    rw [Nat.min_zero, Nat.add_zero]
    exact pair hn hn9 a7 a7_ok a7_common
  · exact triple hn hn9 a8 rfl rfl rfl (by decide +kernel) a8_ok a8_common
  · exact triple hn hn9 a9 rfl rfl rfl (by decide +kernel) a9_ok a9_common
  · exact triple hn hn9 a10 rfl rfl rfl (by decide +kernel) a10_ok a10_common
  · exact triple hn hn9 a11 rfl rfl rfl (by decide +kernel) a11_ok a11_common
  · exact triple hn hn9 a12 rfl rfl rfl (by decide +kernel) a12_ok a12_common
  · exact triple hn hn9 a13 rfl rfl rfl (by decide +kernel) a13_ok a13_common
  · exact triple hn hn9 a14 rfl rfl rfl (by decide +kernel) a14_ok a14_common
  · exact triple hn hn9 a15 rfl rfl rfl (by decide +kernel) a15_ok a15_common
  · exact triple hn hn9 a16 rfl rfl rfl (by decide +kernel) a16_ok a16_common
  · exact triple hn hn9 a17 rfl rfl rfl (by decide +kernel) a17_ok a17_common
  · exact triple hn hn9 a18 rfl rfl rfl (by decide +kernel) a18_ok a18_common
  · exact triple hn hn9 a19 rfl rfl rfl (by decide +kernel) a19_ok a19_common
  · exact triple hn hn9 a20 rfl rfl rfl (by decide +kernel) a20_ok a20_common
  · exact triple hn hn9 a21 rfl rfl rfl (by decide +kernel) a21_ok a21_common
  · change min (low 9 1000000 n 2) 974582 + min (low 9 1000000 n 3) 0 +
        min (low 9 1000000 n 7) 599999 < 1572542
    rw [Nat.min_zero, Nat.add_zero]
    exact pair hn hn9 a22 a22_ok a22_common

end Erdos699.Peaks.Eight.Grid.LastSix
