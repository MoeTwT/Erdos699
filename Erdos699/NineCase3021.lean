module

public import Erdos699.NineCase2031
public import Erdos699.NineGain3021
public import Erdos699.NineCase3021Rows1
public import Erdos699.NineCase3021Rows2

/-!
# Exclusion of the permutation (3, 0, 2, 1)
-/

@[expose] public section
namespace Erdos699.Peaks.Nine.Portfolio
open Slots Fourteen

set_option exponentiation.threshold 1000000000
set_option maxRecDepth 16000
set_option maxHeartbeats 30000000

private def profiles : List Multi.Profile :=
  [⟨P54.m,181,5187⟩, ⟨P99.m,289,9089⟩, ⟨P164.m,462,17878⟩]

private def edgesUsed :=
  PairBounds.edges ++ (MoreEdges.edges ++ Multi.baseEdges)

private def aux3021 : List Combine.Row := [Gain.cut0, Gain.cut2, Gain.cut3, Gain.cut4, Gain.cut5, Gain.cut6, Gain.cut7, Gain.cut8, Gain.cut9, Gain.cut84, Gain.cut88, Gain.cut96, Gain.cut98, Gain.cut99, Gain.cut100, Gain.cut102, Gain.cut103, Gain.cut104, Gain.cut105, Gain.cut106, Gain.cut107, Gain.cut108, Gain.cut109, Gain.cut110, Gain.cut111, Gain.cut112, Gain.cut113, Gain.cut114, Gain.cut115, Gain.cut116, Gain.cut117, Gain.cut118, Gain.cut119, Gain.cut120]

private def rows3021 : List Joint := [Nine.Rows.p9, Nine.Rows.s4, Nine.Rows.u9, Nine.Rows.v10, Nine.Rows.v29, Nine.Rows.v41, Nine.Rows.v54, Nine.Rows.v74, Nine.Rows.v80, Nine.Rows.c3021r1, Nine.Rows.c3021r2, Nine.Rows.c3021r3, Nine.Rows.c3021r4, Nine.Rows.c3021r5, Nine.Rows.c3021r6, Nine.Rows.c3021r7, Nine.Rows.c3021r8, Nine.Rows.c3021r9, Nine.Rows.c3021r10, Nine.Rows.c3021r11, Nine.Rows.c3021r12, Nine.Rows.c3021r13, Nine.Rows.c3021r14, Nine.Rows.c3021r15, Nine.Rows.c3021r16, Nine.Rows.c3021r17, Nine.Rows.c3021r18, Nine.Rows.c3021r19, Nine.Rows.c3021r20, Nine.Rows.c3021r21, Nine.Rows.c3021r22, Nine.Rows.c3021r23, Nine.Rows.c3021r24, Nine.Rows.c3021r25, Nine.Rows.c3021r26, Nine.Rows.c3021r27, Nine.Rows.c3021r28, Nine.Rows.c3021r29, Nine.Rows.c3021r30, Nine.Rows.c3021r31, Nine.Rows.c3021r32, Nine.Rows.c3021r33, Nine.Rows.c3021r34, Nine.Rows.c3021r35, Nine.Rows.c3021r36, Nine.Rows.c3021r37, Nine.Rows.c3021r38]

private theorem valid3021 : Multi.Verified rows3021 :=
  List.forall_mem_cons.mpr ⟨⟨Nine.Rows.p9_numeric, Nine.Rows.p9_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.s4_numeric, Nine.Rows.s4_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.u9_numeric, Nine.Rows.u9_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v10_numeric, Nine.Rows.v10_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v29_numeric, Nine.Rows.v29_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v41_numeric, Nine.Rows.v41_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v54_numeric, Nine.Rows.v54_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v74_numeric, Nine.Rows.v74_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v80_numeric, Nine.Rows.v80_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c3021r1_numeric, Nine.Rows.c3021r1_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c3021r2_numeric, Nine.Rows.c3021r2_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c3021r3_numeric, Nine.Rows.c3021r3_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c3021r4_numeric, Nine.Rows.c3021r4_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c3021r5_numeric, Nine.Rows.c3021r5_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c3021r6_numeric, Nine.Rows.c3021r6_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c3021r7_numeric, Nine.Rows.c3021r7_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c3021r8_numeric, Nine.Rows.c3021r8_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c3021r9_numeric, Nine.Rows.c3021r9_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c3021r10_numeric, Nine.Rows.c3021r10_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c3021r11_numeric, Nine.Rows.c3021r11_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c3021r12_numeric, Nine.Rows.c3021r12_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c3021r13_numeric, Nine.Rows.c3021r13_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c3021r14_numeric, Nine.Rows.c3021r14_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c3021r15_numeric, Nine.Rows.c3021r15_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c3021r16_numeric, Nine.Rows.c3021r16_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c3021r17_numeric, Nine.Rows.c3021r17_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c3021r18_numeric, Nine.Rows.c3021r18_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c3021r19_numeric, Nine.Rows.c3021r19_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c3021r20_numeric, Nine.Rows.c3021r20_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c3021r21_numeric, Nine.Rows.c3021r21_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c3021r22_numeric, Nine.Rows.c3021r22_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c3021r23_numeric, Nine.Rows.c3021r23_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c3021r24_numeric, Nine.Rows.c3021r24_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c3021r25_numeric, Nine.Rows.c3021r25_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c3021r26_numeric, Nine.Rows.c3021r26_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c3021r27_numeric, Nine.Rows.c3021r27_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c3021r28_numeric, Nine.Rows.c3021r28_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c3021r29_numeric, Nine.Rows.c3021r29_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c3021r30_numeric, Nine.Rows.c3021r30_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c3021r31_numeric, Nine.Rows.c3021r31_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c3021r32_numeric, Nine.Rows.c3021r32_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c3021r33_numeric, Nine.Rows.c3021r33_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c3021r34_numeric, Nine.Rows.c3021r34_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c3021r35_numeric, Nine.Rows.c3021r35_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c3021r36_numeric, Nine.Rows.c3021r36_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c3021r37_numeric, Nine.Rows.c3021r37_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c3021r38_numeric, Nine.Rows.c3021r38_common⟩,
    by simp⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def tree3021 : Branch.Tree :=
  (.edge 103
   (.edge 28
    (.edge 14 (.edge 160 (.edge 36 .leaf .leaf) (.edge 8 .leaf .leaf))
     (.edge 102 (.edge 264 .leaf .leaf) (.edge 57 (.edge 49 .leaf .leaf) (.edge 3 .leaf (.edge 56 .leaf .leaf)))))
    (.edge 308
     (.edge 38
      (.edge 36 (.edge 81 (.edge 100 (.edge 83 .leaf .leaf) .leaf) .leaf)
       (.edge 63
        (.edge 162
         (.edge 34
          (.edge 33
           (.cut 75 ⟨609147,800126,0,872059⟩ (.cut 71 ⟨590252,817136,0,889130⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf) .leaf)
          (.edge 33
           (.edge 84
            (.edge 86
             (.cut 71 ⟨638353,801334,0,856831⟩ (.cut 79 ⟨607524,798215,0,860759⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf)
             (.cut 72 ⟨638023,799163,0,855502⟩ (.cut 79 ⟨607359,798215,0,860924⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf)) (.cut 73 ⟨638940,795524,0,854417⟩ .leaf .leaf .leaf .leaf))
           (.edge 84
            (.edge 86 (.cut 70 ⟨643891,806873,0,849607⟩ .leaf .leaf .leaf .leaf) (.cut 70 ⟨644839,805978,0,849554⟩ .leaf .leaf .leaf .leaf)) (.cut 71 ⟨644444,802972,0,849102⟩ .leaf .leaf .leaf .leaf))))
         (.edge 31
          (.edge 84
           (.edge 86
            (.edge 107 (.cut 70 ⟨644723,807704,0,847944⟩ .leaf .leaf .leaf .leaf) (.cut 70 ⟨644727,807707,0,847937⟩ .leaf .leaf .leaf .leaf))
            (.edge 107 (.cut 70 ⟨645671,806809,0,847891⟩ .leaf .leaf .leaf .leaf) (.cut 70 ⟨645673,806813,0,847885⟩ .leaf .leaf .leaf .leaf)))
           (.edge 107 (.cut 71 ⟨644444,804219,0,847855⟩ .leaf .leaf .leaf .leaf) (.cut 71 ⟨644444,804224,0,847850⟩ .leaf .leaf .leaf .leaf)))
          (.edge 5
           (.edge 13
            (.cut 17 ⟨535730,792807,537808,751992⟩ .leaf .leaf (.cut 73 ⟨640648,802939,0,845294⟩ .leaf .leaf .leaf .leaf) .leaf)
            (.edge 45
             (.cut 17 ⟨535730,791557,539058,751992⟩ .leaf .leaf (.cut 73 ⟨640648,804690,0,843543⟩ .leaf .leaf .leaf .leaf) .leaf) (.cut 17 ⟨535730,790307,540308,751992⟩ .leaf .leaf .leaf .leaf)))
           (.edge 84
            (.edge 86
             (.cut 17 ⟨535730,800589,530026,751992⟩ .leaf .leaf (.cut 68 ⟨650224,814523,0,843399⟩ .leaf .leaf .leaf .leaf) .leaf)
             (.cut 17 ⟨535730,800168,530447,751992⟩ .leaf .leaf (.cut 68 ⟨650224,814102,0,843820⟩ .leaf .leaf .leaf .leaf) .leaf))
            (.cut 17 ⟨535730,798891,531724,751992⟩ .leaf .leaf (.cut 69 ⟨648286,811844,0,844117⟩ .leaf .leaf .leaf .leaf) .leaf))))) (.edge 162 .leaf .leaf)))
      (.edge 8
       (.edge 94
        (.edge 63
         (.edge 5 .leaf (.edge 84 .leaf (.cut 17 ⟨535730,798891,531724,751992⟩ .leaf .leaf .leaf .leaf))) .leaf) .leaf) (.edge 108 (.edge 63 .leaf .leaf) .leaf)))
     (.edge 111
      (.edge 81
       (.edge 100
        (.edge 83
         (.cut 59 ⟨585970,859941,0,949861⟩
          (.cut 53 ⟨555606,879717,0,895964⟩ (.cut 13 ⟨0,0,374105,978995⟩ .leaf .leaf (.combine 2 1 [(43,13),(126,57)]) .leaf) (.cut 60 ⟨564749,858496,0,954942⟩ .leaf .leaf .leaf .leaf) .leaf .leaf) .leaf .leaf .leaf)
         (.cut 61 ⟨587980,847261,0,909074⟩
          (.cut 53 ⟨556611,878712,0,895964⟩
           (.cut 58 ⟨535760,889230,0,874695⟩ (.cut 58 ⟨525334,899656,0,874695⟩ .leaf .leaf .leaf .leaf) (.cut 51 ⟨545455,878075,0,905057⟩ .leaf .leaf .leaf .leaf) .leaf .leaf) (.combine 2 1 [(43,14),(126,51)]) .leaf .leaf) .leaf .leaf .leaf))
        (.edge 4
         (.edge 36
          (.cut 65 ⟨594050,831926,0,894008⟩
           (.cut 62 ⟨576000,842086,0,918020⟩
            (.cut 51 ⟨562208,861322,0,905057⟩
             (.cut 28 ⟨0,0,475970,921926⟩ .leaf .leaf
              (.cut 33 ⟨0,0,465173,925273⟩ .leaf .leaf (.combine 2 1 [(43,33),(126,51)]) (.combine 2 1 [(43,12),(126,51)])) .leaf)
             (.cut 28 ⟨0,0,475970,921926⟩ .leaf .leaf (.cut 33 ⟨0,0,465173,925273⟩ .leaf .leaf .leaf .leaf) .leaf) .leaf .leaf) .leaf .leaf
            (.cut 51 ⟨574518,855581,0,898488⟩ (.cut 51 ⟨561496,862092,0,904999⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf)) .leaf .leaf (.cut 79 ⟨605193,798215,0,863090⟩ .leaf .leaf .leaf .leaf))
          (.edge 10
           (.edge 33
            (.cut 74 ⟨601623,809936,0,873537⟩
             (.cut 17 ⟨535730,827807,502808,751992⟩ .leaf .leaf (.combine 2 1 [(43,12),(126,51)]) .leaf) .leaf .leaf .leaf)
            (.edge 107
             (.edge 162 (.cut 82 ⟨610769,791344,0,853483⟩ .leaf .leaf .leaf .leaf) (.cut 82 ⟨612016,791344,0,852236⟩ .leaf .leaf .leaf .leaf)) (.edge 106 .leaf (.cut 17 ⟨535730,822207,508408,751992⟩ .leaf .leaf .leaf .leaf))))
           (.edge 35
            (.cut 74 ⟨601623,809936,0,873537⟩ (.cut 17 ⟨535730,832410,498205,751992⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf)
            (.cut 74 ⟨601623,809936,0,873537⟩ (.cut 17 ⟨535730,842421,488194,751992⟩ .leaf .leaf .leaf .leaf) .leaf .leaf (.cut 17 ⟨535730,842421,488194,751992⟩ .leaf .leaf .leaf .leaf)))))
         (.edge 36
          (.cut 65 ⟨594050,831926,0,894008⟩
           (.cut 51 ⟨556845,872877,0,898865⟩
            (.cut 58 ⟨535877,889113,0,874695⟩
             (.cut 28 ⟨0,0,475970,921926⟩ .leaf .leaf
              (.cut 58 ⟨525393,899597,0,874695⟩
               (.cut 33 ⟨0,0,465173,925273⟩ .leaf .leaf .leaf (.cut 34 ⟨0,894054,0,909247⟩ .leaf .leaf .leaf .leaf))
               (.cut 34 ⟨0,883713,0,919588⟩ .leaf (.cut 33 ⟨0,0,465173,925273⟩ .leaf .leaf .leaf .leaf) .leaf .leaf) .leaf .leaf)
              (.cut 34 ⟨0,895728,0,907573⟩ .leaf (.cut 23 ⟨0,885734,0,911933⟩ .leaf .leaf .leaf .leaf) .leaf
               (.cut 58 ⟨525393,899597,0,874695⟩ (.cut 24 ⟨0,900001,480034,0⟩ .leaf .leaf .leaf .leaf) (.combine 2 1 [(42,34),(22,24),(126,5)]) .leaf .leaf)))
             (.cut 28 ⟨0,0,475970,921926⟩ .leaf .leaf
              (.cut 51 ⟨545631,877899,0,905057⟩
               (.cut 33 ⟨0,0,465173,925273⟩ .leaf .leaf
                (.cut 44 ⟨0,0,459746,930643⟩ .leaf .leaf (.cut 34 ⟨0,883713,0,919588⟩ .leaf (.combine 2 1 [(148,46),(21,58)]) .leaf .leaf) (.cut 34 ⟨0,883713,0,919588⟩ .leaf .leaf .leaf .leaf)) (.cut 12 ⟨0,0,465859,902511⟩ .leaf .leaf .leaf .leaf))
               (.cut 33 ⟨0,0,465173,925273⟩ .leaf .leaf (.cut 51 ⟨551238,872292,0,905057⟩ .leaf .leaf .leaf .leaf) (.cut 12 ⟨0,0,465859,902511⟩ .leaf .leaf .leaf .leaf)) .leaf .leaf)
              (.cut 51 ⟨545631,877899,0,905057⟩
               (.cut 17 ⟨535730,849112,481503,751992⟩ .leaf .leaf (.cut 58 ⟨540754,884236,0,874695⟩ .leaf .leaf .leaf .leaf) .leaf) .leaf .leaf .leaf)) .leaf .leaf)
            (.cut 62 ⟨576000,842086,0,918020⟩
             (.cut 28 ⟨0,0,475970,921926⟩ .leaf .leaf
              (.cut 51 ⟨563326,860204,0,905057⟩
               (.cut 33 ⟨0,0,465173,925273⟩ .leaf .leaf (.combine 2 1 [(43,33),(126,51)]) (.combine 2 1 [(43,12),(126,51)])) (.cut 33 ⟨0,0,465173,925273⟩ .leaf .leaf .leaf .leaf) .leaf .leaf) (.cut 51 ⟨563326,860204,0,905057⟩ .leaf .leaf .leaf .leaf)) .leaf .leaf
             (.cut 51 ⟨575262,854091,0,899234⟩ (.cut 51 ⟨562957,860573,0,905057⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf)) .leaf (.cut 58 ⟨556379,877261,0,866045⟩ .leaf .leaf .leaf .leaf)) .leaf .leaf
           (.cut 51 ⟨598906,872877,0,856804⟩ (.cut 58 ⟨556379,879689,0,863617⟩ .leaf .leaf .leaf .leaf) (.cut 79 ⟨605193,798215,0,863090⟩ .leaf .leaf .leaf .leaf) .leaf .leaf))
          (.cut 51 ⟨594234,868205,0,866148⟩
           (.cut 5 ⟨557209,873056,476915,802544⟩
            (.cut 17 ⟨530251,849112,486982,751992⟩
             (.cut 24 ⟨0,888088,491947,0⟩ .leaf .leaf
              (.cut 24 ⟨0,899084,480951,0⟩ .leaf .leaf (.cut 58 ⟨522580,902410,0,874695⟩ .leaf .leaf .leaf .leaf) .leaf) .leaf) .leaf
             (.cut 58 ⟨536059,888931,0,874695⟩
              (.cut 58 ⟨525484,899506,0,874695⟩ (.cut 24 ⟨0,901567,478468,0⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf) .leaf .leaf .leaf) .leaf) (.cut 17 ⟨535730,844865,485750,751992⟩ .leaf .leaf .leaf .leaf)
            (.cut 54 ⟨564534,880383,0,878326⟩
             (.cut 58 ⟨539721,885269,0,874695⟩ (.cut 58 ⟨527315,897675,0,874695⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf) .leaf .leaf .leaf) .leaf)
           (.cut 74 ⟨601623,809936,0,873537⟩ (.cut 17 ⟨535730,842440,488175,751992⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf) .leaf
           (.cut 5 ⟨571743,865789,469648,802544⟩ .leaf .leaf (.cut 81 ⟨617775,793621,0,847813⟩ .leaf .leaf .leaf .leaf) .leaf)))))
       (.edge 73
        (.edge 4
         (.edge 34
          (.edge 10
           (.edge 36
            (.edge 95
             (.cut 70 ⟨598394,819564,0,882413⟩ (.cut 66 ⟨581443,829423,0,905149⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf)
             (.edge 212 (.cut 72 ⟨601027,814722,0,876939⟩ .leaf .leaf .leaf .leaf) (.combine 2 1 [(43,12),(126,67)])))
            (.edge 33
             (.cut 75 ⟨605428,807565,0,868339⟩
              (.cut 17 ⟨535730,827807,502808,751992⟩ .leaf .leaf (.cut 71 ⟨588393,817136,0,890989⟩ .leaf .leaf .leaf .leaf) .leaf) .leaf .leaf .leaf)
             (.edge 107
              (.edge 162 (.cut 78 ⟨617965,800532,0,851677⟩ .leaf .leaf .leaf .leaf) (.cut 78 ⟨619212,800532,0,850430⟩ .leaf .leaf .leaf .leaf))
              (.edge 106 (.cut 78 ⟨619217,800532,0,850425⟩ .leaf .leaf .leaf .leaf) (.cut 78 ⟨619217,800532,0,850425⟩ .leaf .leaf .leaf .leaf)))))
           (.edge 36
            (.edge 95
             (.cut 70 ⟨598394,819564,0,882413⟩
              (.cut 51 ⟨576053,852774,0,899760⟩ (.cut 51 ⟨562235,861295,0,905057⟩ .leaf .leaf .leaf .leaf) (.combine 2 1 [(43,12),(126,63)]) .leaf .leaf) .leaf .leaf (.cut 81 ⟨610628,793621,0,854960⟩ .leaf .leaf .leaf .leaf))
             (.edge 212
              (.cut 72 ⟨601027,814722,0,876939⟩
               (.cut 68 ⟨583853,824464,0,899829⟩ (.cut 51 ⟨568059,859319,0,901209⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf) .leaf .leaf .leaf) (.cut 74 ⟨605429,809936,0,869731⟩ .leaf .leaf .leaf .leaf)))
            (.edge 35
             (.cut 75 ⟨605428,807565,0,868339⟩ (.cut 17 ⟨535730,832410,498205,751992⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf)
             (.cut 75 ⟨605428,807565,0,868339⟩
              (.cut 17 ⟨535730,842421,488194,751992⟩ .leaf (.cut 71 ⟨588393,817136,0,890989⟩ .leaf .leaf .leaf .leaf) .leaf .leaf) .leaf .leaf (.cut 17 ⟨535730,842421,488194,751992⟩ .leaf .leaf .leaf .leaf)))))
          (.edge 10
           (.edge 33
            (.cut 69 ⟨630256,821258,0,852733⟩ (.cut 79 ⟨603475,798215,0,864808⟩ .leaf .leaf .leaf .leaf) .leaf .leaf (.cut 17 ⟨535730,827807,502808,751992⟩ .leaf .leaf .leaf .leaf))
            (.edge 107
             (.edge 162
              (.cut 67 ⟨637709,826936,0,847424⟩ (.cut 81 ⟨612236,793621,0,853352⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf)
              (.cut 66 ⟨639686,829423,0,846906⟩ (.cut 80 ⟨615143,795911,0,851789⟩ .leaf .leaf .leaf .leaf) (.cut 72 ⟨641718,802031,0,848939⟩ .leaf .leaf .leaf .leaf) .leaf .leaf))
             (.edge 106 (.cut 69 ⟨642689,811659,0,849899⟩ .leaf .leaf .leaf .leaf)
              (.cut 66 ⟨639691,829423,0,846901⟩ (.cut 17 ⟨535730,822207,508408,751992⟩ .leaf .leaf .leaf .leaf) (.cut 72 ⟨641722,802034,0,848932⟩ .leaf .leaf .leaf .leaf) .leaf .leaf))))
           (.edge 35
            (.cut 69 ⟨629881,822007,0,852359⟩ (.cut 17 ⟨535730,832410,498205,751992⟩ .leaf .leaf .leaf .leaf) .leaf .leaf (.cut 17 ⟨535730,832410,498205,751992⟩ .leaf .leaf .leaf .leaf))
            (.cut 69 ⟨629881,822007,0,852359⟩ (.cut 17 ⟨535730,842421,488194,751992⟩ .leaf .leaf .leaf .leaf) .leaf .leaf
             (.cut 17 ⟨535730,842421,488194,751992⟩ .leaf .leaf (.cut 64 ⟨653886,836975,0,837135⟩ .leaf .leaf .leaf .leaf) .leaf)))))
         (.edge 37
          (.edge 36
           (.edge 95
            (.cut 51 ⟨590855,862857,0,874875⟩
             (.cut 51 ⟨559371,878599,0,890617⟩
              (.cut 58 ⟨537140,887850,0,874695⟩
               (.cut 58 ⟨526024,898966,0,874695⟩
                (.cut 34 ⟨0,895641,0,907660⟩ .leaf .leaf .leaf (.cut 24 ⟨0,900001,480034,0⟩ .leaf .leaf .leaf .leaf))
                (.cut 34 ⟨0,890084,0,913217⟩ .leaf .leaf .leaf (.cut 23 ⟨0,891708,0,905959⟩ .leaf .leaf .leaf .leaf)) .leaf .leaf)
               (.cut 51 ⟨547525,876005,0,905057⟩
                (.cut 17 ⟨535730,849112,481503,751992⟩ .leaf .leaf (.cut 58 ⟨542332,882658,0,874695⟩ .leaf .leaf .leaf .leaf) .leaf) .leaf .leaf .leaf) .leaf .leaf)
              (.cut 51 ⟨569865,857611,0,901111⟩ (.cut 51 ⟨557398,866132,0,905057⟩ .leaf .leaf .leaf .leaf) (.cut 65 ⟨578407,831926,0,909651⟩ .leaf .leaf .leaf .leaf) .leaf .leaf) .leaf .leaf)
             (.cut 70 ⟨598394,819564,0,882413⟩ (.cut 66 ⟨581443,829423,0,905149⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf) .leaf (.cut 81 ⟨614397,793621,0,851191⟩ .leaf .leaf .leaf .leaf))
            (.edge 212
             (.cut 51 ⟨594561,863552,0,870474⟩
              (.cut 53 ⟨564441,879962,0,886884⟩
               (.cut 58 ⟨539675,885315,0,874695⟩
                (.cut 58 ⟨527292,897698,0,874695⟩
                 (.cut 34 ⟨0,898189,0,905112⟩ .leaf .leaf .leaf (.cut 24 ⟨0,900001,480034,0⟩ .leaf .leaf .leaf .leaf))
                 (.cut 23 ⟨0,889181,0,908486⟩ .leaf .leaf .leaf (.combine 2 2 [(1,12),(85,23),(43,24),(252,5)])) .leaf .leaf) (.cut 58 ⟨552058,872932,0,874695⟩ .leaf .leaf .leaf .leaf) .leaf .leaf)
               (.cut 51 ⟨573580,858983,0,896024⟩ (.cut 51 ⟨559594,865976,0,903017⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf) .leaf .leaf)
              (.cut 72 ⟨601027,814722,0,876939⟩ (.combine 2 1 [(43,12),(126,51)]) .leaf .leaf .leaf) .leaf
              (.cut 5 ⟨571743,877702,457735,802544⟩ .leaf .leaf (.cut 79 ⟨619450,798215,0,848833⟩ .leaf .leaf .leaf .leaf) .leaf))
             (.edge 12
              (.cut 51 ⟨598106,865574,0,864907⟩
               (.cut 54 ⟨566465,878722,0,878056⟩
                (.cut 58 ⟨540687,884303,0,874695⟩
                 (.cut 58 ⟨527798,897192,0,874695⟩
                  (.cut 24 ⟨0,900001,480034,0⟩ .leaf .leaf (.cut 58 ⟨521985,903005,0,874695⟩ .leaf .leaf .leaf .leaf) .leaf) (.combine 2 2 [(1,12),(85,23),(43,24),(252,5)]) .leaf .leaf) .leaf .leaf .leaf) .leaf .leaf .leaf) (.cut 74 ⟨604179,809936,0,870981⟩ .leaf .leaf .leaf .leaf) .leaf
               (.cut 5 ⟨571743,877702,457735,802544⟩ .leaf .leaf (.cut 77 ⟨624357,802863,0,846652⟩ .leaf .leaf .leaf .leaf) .leaf))
              (.cut 74 ⟨605429,809936,0,869731⟩ (.cut 53 ⟨569908,872119,0,889260⟩ .leaf .leaf .leaf .leaf) .leaf .leaf (.cut 77 ⟨623195,802863,0,847814⟩ .leaf .leaf .leaf .leaf)))))
           (.edge 12
            (.cut 51 ⟨598568,866038,0,863981⟩
             (.cut 5 ⟨560097,871612,475471,802544⟩
              (.cut 17 ⟨531695,849112,485538,751992⟩
               (.cut 24 ⟨0,888088,491947,0⟩ .leaf .leaf
                (.cut 24 ⟨0,899084,480951,0⟩ .leaf .leaf (.cut 58 ⟨523302,901688,0,874695⟩ .leaf .leaf .leaf .leaf) .leaf) .leaf) .leaf
               (.cut 58 ⟨537503,887487,0,874695⟩
                (.cut 58 ⟨526206,898784,0,874695⟩ (.cut 24 ⟨0,902073,477962,0⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf) .leaf .leaf .leaf) .leaf) (.cut 17 ⟨535730,844143,486472,751992⟩ .leaf .leaf .leaf .leaf)
              (.cut 54 ⟨566465,879417,0,877361⟩
               (.cut 58 ⟨540687,884303,0,874695⟩ (.combine 2 1 [(43,12),(126,57)]) .leaf .leaf .leaf) .leaf .leaf .leaf) .leaf)
             (.cut 75 ⟨604178,807565,0,869589⟩ (.cut 17 ⟨535730,841356,489259,751992⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf) .leaf
             (.cut 5 ⟨571743,865789,469648,802544⟩ .leaf .leaf (.cut 77 ⟨624820,802863,0,846189⟩ .leaf .leaf .leaf .leaf) .leaf))
            (.cut 75 ⟨605428,807565,0,868339⟩
             (.cut 5 ⟨570606,857454,479120,802544⟩ (.combine 2 1 [(42,23),(22,24),(126,5)]) (.cut 17 ⟨535730,837064,493551,751992⟩ .leaf .leaf .leaf .leaf) (.cut 53 ⟨569908,872814,0,888565⟩ .leaf .leaf .leaf .leaf) .leaf) .leaf .leaf
             (.cut 5 ⟨571743,856885,478552,802544⟩ .leaf .leaf (.cut 77 ⟨623891,802863,0,847118⟩ .leaf .leaf .leaf .leaf) .leaf))))
          (.edge 34
           (.edge 36
            (.edge 95
             (.cut 70 ⟨598394,819564,0,882413⟩
              (.cut 51 ⟨572413,860055,0,896119⟩
               (.cut 55 ⟨558884,872506,0,887868⟩
                (.cut 51 ⟨548189,875341,0,905057⟩
                 (.cut 17 ⟨535730,849112,481503,751992⟩ .leaf .leaf (.cut 51 ⟨543521,880009,0,905057⟩ .leaf .leaf .leaf .leaf) .leaf) .leaf .leaf .leaf) (.cut 51 ⟨561718,861812,0,905057⟩ .leaf .leaf .leaf .leaf) .leaf .leaf) (.cut 66 ⟨581443,829423,0,905149⟩ .leaf .leaf .leaf .leaf) .leaf .leaf) .leaf .leaf (.cut 81 ⟨610628,793621,0,854960⟩ .leaf .leaf .leaf .leaf))
             (.edge 212
              (.cut 72 ⟨601027,814722,0,876939⟩
               (.cut 51 ⟨575867,860876,0,891844⟩
                (.cut 54 ⟨561262,871431,0,890550⟩ (.cut 51 ⟨549378,874152,0,905057⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf) .leaf .leaf .leaf) .leaf .leaf (.cut 80 ⟨615542,795911,0,851390⟩ .leaf .leaf .leaf .leaf))
              (.cut 74 ⟨605429,809936,0,869731⟩
               (.cut 71 ⟨587698,817136,0,891684⟩ (.cut 53 ⟨569908,869000,0,892379⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf) .leaf .leaf (.cut 77 ⟨623195,802863,0,847814⟩ .leaf .leaf .leaf .leaf))))
            (.cut 75 ⟨605428,807565,0,868339⟩
             (.cut 17 ⟨535730,849112,481503,751992⟩ .leaf (.cut 71 ⟨588393,817136,0,890989⟩ .leaf .leaf .leaf .leaf) .leaf .leaf) .leaf .leaf
             (.cut 17 ⟨535730,849112,481503,751992⟩ .leaf .leaf (.cut 77 ⟨623891,802863,0,847118⟩ .leaf .leaf .leaf .leaf) .leaf)))
           (.cut 69 ⟨629881,822007,0,852359⟩ (.cut 79 ⟨603288,798215,0,864995⟩ .leaf .leaf .leaf .leaf) .leaf .leaf
            (.cut 17 ⟨535730,849112,481503,751992⟩ .leaf .leaf (.cut 64 ⟨653886,836975,0,837135⟩ .leaf .leaf .leaf .leaf) .leaf)))))
        (.edge 63
         (.edge 34
          (.edge 36 .leaf
           (.edge 33
            (.cut 75 ⟨606023,806375,0,868934⟩ (.cut 71 ⟨588690,817136,0,890692⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf)
            (.edge 107
             (.edge 162 (.cut 78 ⟨617965,800532,0,851677⟩ .leaf .leaf .leaf .leaf) (.cut 78 ⟨619212,800532,0,850430⟩ .leaf .leaf .leaf .leaf))
             (.edge 106 (.cut 78 ⟨619217,800532,0,850425⟩ .leaf .leaf .leaf .leaf) (.cut 78 ⟨619217,800532,0,850425⟩ .leaf .leaf .leaf .leaf)))))
          (.edge 33
           (.edge 86
            (.edge 101
             (.cut 68 ⟨637085,812469,0,858592⟩ (.cut 79 ⟨606890,798215,0,861393⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf)
             (.cut 69 ⟨638666,808437,0,857144⟩ (.cut 79 ⟨607680,798215,0,860603⟩ .leaf .leaf .leaf .leaf) .leaf .leaf (.cut 65 ⟨655393,825164,0,839427⟩ .leaf .leaf .leaf .leaf)))
            (.edge 84
             (.cut 72 ⟨638023,799163,0,855502⟩ (.cut 79 ⟨607359,798215,0,860924⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf) (.cut 73 ⟨638940,795524,0,854417⟩ .leaf .leaf .leaf .leaf)))
           (.edge 86
            (.edge 101
             (.edge 107
              (.edge 162
               (.cut 66 ⟨643961,819347,0,852707⟩ (.cut 79 ⟨616709,798215,0,851574⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf) (.cut 66 ⟨644793,820178,0,851044⟩ .leaf .leaf .leaf .leaf))
              (.edge 106 (.cut 69 ⟨643335,811336,0,849576⟩ .leaf .leaf .leaf .leaf)
               (.cut 66 ⟨644797,820181,0,851037⟩ .leaf (.cut 76 ⟨635036,793207,0,849348⟩ .leaf .leaf .leaf .leaf) .leaf .leaf)))
             (.edge 107
              (.edge 162
               (.cut 67 ⟨645527,815299,0,851243⟩ (.cut 78 ⟨618172,800532,0,851470⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf) (.cut 67 ⟨646359,816130,0,849580⟩ .leaf .leaf .leaf .leaf))
              (.edge 106 (.cut 69 ⟨645355,810326,0,848566⟩ .leaf .leaf .leaf .leaf) (.cut 67 ⟨646363,816133,0,849573⟩ .leaf .leaf .leaf .leaf))))
            (.edge 107
             (.edge 162
              (.edge 84 (.cut 70 ⟨644839,805978,0,849554⟩ .leaf .leaf .leaf .leaf) (.cut 71 ⟨644444,802972,0,849102⟩ .leaf .leaf .leaf .leaf))
              (.edge 84 (.cut 70 ⟨645671,806809,0,847891⟩ .leaf .leaf .leaf .leaf) (.cut 71 ⟨644444,804219,0,847855⟩ .leaf .leaf .leaf .leaf)))
             (.edge 84 (.cut 70 ⟨645673,806813,0,847885⟩ .leaf .leaf .leaf .leaf) (.cut 71 ⟨644444,804224,0,847850⟩ .leaf .leaf .leaf .leaf)))))) (.edge 34 .leaf .leaf))))
      (.edge 7
       (.edge 112
        (.edge 4
         (.edge 10
          (.edge 33
           (.cut 74 ⟨600200,809936,0,874960⟩
            (.cut 17 ⟨535730,827807,502808,751992⟩ .leaf .leaf (.combine 2 1 [(43,12),(126,51)]) .leaf) .leaf .leaf .leaf)
           (.edge 107 (.edge 162 (.cut 17 ⟨535730,825818,504797,751992⟩ .leaf .leaf .leaf .leaf) .leaf) .leaf))
          (.edge 35
           (.cut 74 ⟨600200,809936,0,874960⟩ (.cut 17 ⟨535730,832410,498205,751992⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf)
           (.cut 74 ⟨600200,809936,0,874960⟩ (.cut 17 ⟨535730,842421,488194,751992⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf)))
         (.cut 51 ⟨586909,880009,0,861669⟩
          (.cut 55 ⟨553206,892380,0,873672⟩
           (.cut 5 ⟨524523,897399,485258,802544⟩
            (.cut 5 ⟨505785,906192,495203,802544⟩
             (.cut 24 ⟨0,896088,483947,0⟩ .leaf .leaf (.cut 24 ⟨0,902073,477962,0⟩ .leaf .leaf .leaf .leaf) .leaf)
             (.cut 24 ⟨0,886143,493892,0⟩ .leaf .leaf (.cut 24 ⟨0,896167,483868,0⟩ .leaf .leaf .leaf .leaf) .leaf)
             (.cut 24 ⟨0,902073,477962,0⟩ .leaf .leaf
              (.cut 54 ⟨515567,917126,0,890550⟩
               (.cut 12 ⟨0,0,469479,898891⟩ .leaf .leaf
                (.cut 12 ⟨0,0,465859,902511⟩ .leaf .leaf (.cut 49 ⟨0,921504,0,902797⟩ .leaf .leaf .leaf .leaf) (.combine 2 2 [(127,12),(169,47),(211,53)]))
                (.cut 45 ⟨0,922714,474595,0⟩ .leaf (.cut 12 ⟨0,0,472755,895615⟩ .leaf .leaf .leaf .leaf) (.combine 2 2 [(127,12),(169,48),(211,53)]) .leaf)) (.cut 57 ⟨518745,911349,0,885202⟩ .leaf .leaf .leaf .leaf) .leaf .leaf) .leaf) .leaf) (.combine 2 1 [(42,23),(22,24),(126,5)])
            (.cut 58 ⟨526057,898933,0,874695⟩
             (.cut 54 ⟨516334,916359,0,890550⟩
              (.cut 24 ⟨0,902073,477962,0⟩ .leaf .leaf
               (.cut 53 ⟨512788,922535,0,895964⟩
                (.cut 12 ⟨0,0,469479,898891⟩ .leaf .leaf (.cut 49 ⟨0,921504,0,902797⟩ .leaf .leaf .leaf .leaf) (.cut 48 ⟨0,920714,472596,0⟩ .leaf .leaf .leaf .leaf))
                (.cut 12 ⟨0,0,469479,898891⟩ .leaf .leaf (.cut 12 ⟨0,0,465859,902511⟩ .leaf .leaf .leaf .leaf) (.cut 12 ⟨0,0,472755,895615⟩ .leaf .leaf .leaf .leaf)) .leaf (.combine 2 1 [(148,45),(42,53)])) .leaf)
              (.cut 24 ⟨0,902073,477962,0⟩ .leaf .leaf (.cut 57 ⟨519896,910198,0,885202⟩ .leaf .leaf .leaf .leaf) .leaf) .leaf
              (.cut 56 ⟨518777,915226,0,883271⟩ (.cut 24 ⟨0,902073,477962,0⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf)) .leaf .leaf .leaf) .leaf)
           (.cut 17 ⟨535730,849112,481503,751992⟩ (.combine 2 1 [(42,23),(22,24),(126,5)]) .leaf (.cut 53 ⟨568450,873922,0,888915⟩ .leaf .leaf .leaf .leaf) .leaf) .leaf .leaf)
          (.cut 74 ⟨600200,809936,0,874960⟩ (.cut 17 ⟨535730,848342,482273,751992⟩ .leaf .leaf .leaf .leaf) .leaf .leaf (.cut 83 ⟨610288,789080,0,852636⟩ .leaf .leaf .leaf .leaf)) .leaf
          (.cut 5 ⟨571743,873789,461648,802544⟩ .leaf .leaf (.cut 5 ⟨571743,899935,435502,802544⟩ .leaf .leaf .leaf .leaf) .leaf)))
        (.edge 72
         (.cut 53 ⟨569908,909558,0,851821⟩
          (.cut 55 ⟨532594,916604,0,870060⟩
           (.cut 53 ⟨515773,924962,0,890552⟩
            (.cut 25 ⟨0,942152,0,884415⟩ .leaf (.cut 15 ⟨0,934308,0,899530⟩ .leaf (.combine 2 1 [(169,35),(21,36)]) .leaf .leaf) .leaf .leaf) .leaf .leaf
            (.cut 25 ⟨0,950563,0,876004⟩ .leaf
             (.cut 57 ⟨521743,913852,0,879701⟩ .leaf .leaf .leaf (.combine 2 1 [(43,30),(126,57)])) .leaf (.cut 29 ⟨0,954123,441121,0⟩ .leaf (.combine 2 1 [(169,37),(21,38)]) .leaf .leaf))) .leaf .leaf
           (.cut 58 ⟨548264,903005,0,848416⟩
            (.cut 58 ⟨537442,903005,0,859238⟩ (.cut 29 ⟨0,954123,441121,0⟩ .leaf .leaf .leaf .leaf) .leaf .leaf (.cut 29 ⟨0,954123,441121,0⟩ .leaf .leaf .leaf .leaf)) .leaf .leaf
            (.cut 5 ⟨558195,906192,442793,802544⟩ (.cut 29 ⟨0,954123,441121,0⟩ .leaf .leaf .leaf .leaf) .leaf (.combine 2 1 [(64,29),(126,53)]) .leaf))) (.cut 51 ⟨592294,869239,0,867054⟩ .leaf .leaf .leaf .leaf) .leaf
          (.cut 5 ⟨571743,906192,429245,802544⟩
           (.cut 54 ⟨561895,919374,0,841974⟩
            (.cut 58 ⟨553377,903005,0,843303⟩ (.cut 29 ⟨0,954123,441121,0⟩ .leaf .leaf .leaf .leaf) .leaf .leaf (.combine 2 1 [(64,20),(42,57),(84,5)])) .leaf .leaf .leaf) .leaf
           (.cut 52 ⟨585023,947430,0,834141⟩ .leaf
            (.cut 53 ⟨569908,924962,0,836417⟩ .leaf .leaf .leaf
             (.cut 26 ⟨594923,941258,423073,830245⟩ .leaf .leaf
              (.cut 40 ⟨627946,942764,0,0⟩ (.cut 42 ⟨569605,932530,0,0⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf) (.cut 40 ⟨627946,942764,0,0⟩ .leaf .leaf .leaf .leaf))) .leaf
            (.cut 27 ⟨623024,955522,0,0⟩
             (.cut 31 ⟨616306,958393,0,0⟩
              (.cut 41 ⟨609848,958654,0,0⟩ (.cut 43 ⟨603641,958904,0,0⟩ .leaf .leaf .leaf .leaf) (.cut 43 ⟨609846,952699,0,0⟩ .leaf .leaf .leaf .leaf) .leaf .leaf)
              (.cut 41 ⟨616304,952198,0,0⟩ (.cut 26 ⟨594923,942931,423374,828271⟩ .leaf .leaf .leaf .leaf) (.cut 26 ⟨594923,942931,423374,828271⟩ .leaf .leaf .leaf .leaf) .leaf .leaf) .leaf .leaf)
             (.cut 32 ⟨626338,949247,0,0⟩
              (.cut 26 ⟨594923,942931,423374,828271⟩ .leaf .leaf (.cut 42 ⟨569605,932530,0,0⟩ .leaf .leaf .leaf .leaf) (.cut 42 ⟨569605,932530,0,0⟩ .leaf .leaf .leaf .leaf))
              (.cut 26 ⟨594923,942931,423374,828271⟩ .leaf .leaf (.cut 40 ⟨627038,943672,0,0⟩ .leaf .leaf .leaf .leaf) (.cut 40 ⟨627038,943672,0,0⟩ .leaf .leaf .leaf .leaf)) .leaf .leaf) .leaf .leaf)) (.combine 2 1 [(42,19),(22,20),(126,21)])))
         (.edge 93
          (.cut 53 ⟨569908,912608,0,848771⟩ .leaf .leaf .leaf
           (.cut 52 ⟨585023,949493,0,832078⟩ .leaf .leaf .leaf (.combine 2 1 [(64,22),(126,16)])))
          (.cut 52 ⟨574814,942204,0,849576⟩ (.combine 2 1 [(43,15),(126,52)]) .leaf .leaf (.combine 2 1 [(64,18),(126,16)])))))
       (.edge 73
        (.edge 4
         (.edge 34
          (.edge 10
           (.edge 33
            (.cut 75 ⟨605753,807565,0,868014⟩
             (.cut 17 ⟨535730,827807,502808,751992⟩ .leaf .leaf (.cut 71 ⟨588881,817136,0,890501⟩ .leaf .leaf .leaf .leaf) .leaf) .leaf .leaf .leaf)
            (.edge 107
             (.edge 162 (.cut 78 ⟨617965,800532,0,851677⟩ .leaf .leaf .leaf .leaf) (.cut 78 ⟨619212,800532,0,850430⟩ .leaf .leaf .leaf .leaf))
             (.edge 106 (.cut 78 ⟨619217,800532,0,850425⟩ .leaf .leaf .leaf .leaf) (.cut 78 ⟨619217,800532,0,850425⟩ .leaf .leaf .leaf .leaf))))
           (.edge 35
            (.cut 75 ⟨605753,807565,0,868014⟩ (.cut 17 ⟨535730,832410,498205,751992⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf)
            (.cut 75 ⟨605753,807565,0,868014⟩ (.cut 17 ⟨535730,842421,488194,751992⟩ .leaf .leaf .leaf .leaf) .leaf .leaf (.cut 17 ⟨535730,842421,488194,751992⟩ .leaf .leaf .leaf .leaf))))
          (.edge 10
           (.edge 33
            (.cut 69 ⟨630256,821258,0,852733⟩ (.cut 79 ⟨603475,798215,0,864808⟩ .leaf .leaf .leaf .leaf) .leaf .leaf (.cut 17 ⟨535730,827807,502808,751992⟩ .leaf .leaf .leaf .leaf))
            (.edge 107
             (.edge 162
              (.cut 67 ⟨637709,826936,0,847424⟩ (.cut 81 ⟨612236,793621,0,853352⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf)
              (.cut 66 ⟨639686,829423,0,846906⟩ (.cut 80 ⟨615143,795911,0,851789⟩ .leaf .leaf .leaf .leaf) (.cut 72 ⟨641718,802031,0,848939⟩ .leaf .leaf .leaf .leaf) .leaf .leaf))
             (.edge 106 (.cut 69 ⟨642689,811659,0,849899⟩ .leaf .leaf .leaf .leaf)
              (.cut 66 ⟨639691,829423,0,846901⟩ (.cut 17 ⟨535730,822207,508408,751992⟩ .leaf .leaf .leaf .leaf) (.cut 72 ⟨641722,802034,0,848932⟩ .leaf .leaf .leaf .leaf) .leaf .leaf))))
           (.edge 35
            (.cut 69 ⟨629881,822007,0,852359⟩ (.cut 17 ⟨535730,832410,498205,751992⟩ .leaf .leaf .leaf .leaf) .leaf .leaf (.cut 17 ⟨535730,832410,498205,751992⟩ .leaf .leaf .leaf .leaf))
            (.cut 69 ⟨629881,822007,0,852359⟩ (.cut 17 ⟨535730,842421,488194,751992⟩ .leaf .leaf .leaf .leaf) .leaf .leaf
             (.cut 17 ⟨535730,842421,488194,751992⟩ .leaf .leaf (.cut 64 ⟨653886,836975,0,837135⟩ .leaf .leaf .leaf .leaf) .leaf)))))
         (.edge 37
          (.edge 12
           (.cut 51 ⟨598150,867526,0,862911⟩
            (.cut 54 ⟨566465,880696,0,876082⟩
             (.cut 17 ⟨534879,849112,482354,751992⟩
              (.cut 5 ⟨517002,894113,496065,802544⟩
               (.cut 5 ⟨505084,900072,502024,802544⟩ .leaf (.cut 24 ⟨0,883226,496809,0⟩ .leaf .leaf .leaf .leaf) (.cut 24 ⟨0,894999,485036,0⟩ .leaf .leaf .leaf .leaf) .leaf) (.combine 2 1 [(42,23),(22,24),(126,5)])
               (.cut 24 ⟨0,897979,482056,0⟩ .leaf (.combine 2 1 [(42,34),(22,24),(126,5)]) (.cut 58 ⟨523940,901050,0,874695⟩ .leaf .leaf .leaf .leaf) .leaf) .leaf) .leaf
              (.cut 58 ⟨539733,885257,0,874695⟩
               (.cut 58 ⟨526367,898623,0,874695⟩ (.cut 24 ⟨0,902073,477962,0⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf) .leaf .leaf .leaf) .leaf) (.cut 17 ⟨535730,848685,481930,751992⟩ .leaf .leaf .leaf .leaf) .leaf .leaf)
            (.cut 75 ⟨604503,807565,0,869264⟩ (.cut 17 ⟨535730,842100,488515,751992⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf) .leaf
            (.cut 5 ⟨571743,866742,468695,802544⟩ .leaf .leaf (.cut 77 ⟨625355,802863,0,845654⟩ .leaf .leaf .leaf .leaf) .leaf))
           (.cut 75 ⟨605753,807565,0,868014⟩
            (.cut 5 ⟨570824,857345,479011,802544⟩ (.combine 2 1 [(22,12),(126,5)]) (.cut 17 ⟨535730,837010,493605,751992⟩ .leaf .leaf .leaf .leaf) (.cut 53 ⟨569908,873140,0,888239⟩ .leaf .leaf .leaf .leaf) .leaf) .leaf .leaf
            (.cut 5 ⟨571743,856885,478552,802544⟩ .leaf .leaf (.cut 77 ⟨624054,802863,0,846955⟩ .leaf .leaf .leaf .leaf) .leaf)))
          (.edge 34
           (.cut 75 ⟨605753,807565,0,868014⟩
            (.cut 17 ⟨535730,849112,481503,751992⟩ .leaf (.cut 71 ⟨588881,817136,0,890501⟩ .leaf .leaf .leaf .leaf) .leaf .leaf) .leaf .leaf
            (.cut 17 ⟨535730,849112,481503,751992⟩ .leaf .leaf (.cut 77 ⟨624054,802863,0,846955⟩ .leaf .leaf .leaf .leaf) .leaf))
           (.cut 69 ⟨629881,822007,0,852359⟩ (.cut 79 ⟨603288,798215,0,864995⟩ .leaf .leaf .leaf .leaf) .leaf .leaf
            (.cut 17 ⟨535730,849112,481503,751992⟩ .leaf .leaf (.cut 64 ⟨653886,836975,0,837135⟩ .leaf .leaf .leaf .leaf) .leaf)))))
        (.edge 63
         (.edge 34
          (.edge 33
           (.cut 75 ⟨606240,806592,0,868500⟩ (.cut 71 ⟨589124,817136,0,890258⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf)
           (.edge 107
            (.edge 162 (.cut 78 ⟨617965,800532,0,851677⟩ .leaf .leaf .leaf .leaf) (.cut 78 ⟨619212,800532,0,850430⟩ .leaf .leaf .leaf .leaf))
            (.edge 106 (.cut 78 ⟨619217,800532,0,850425⟩ .leaf .leaf .leaf .leaf) (.cut 78 ⟨619217,800532,0,850425⟩ .leaf .leaf .leaf .leaf))))
          (.edge 33
           (.edge 86
            (.edge 101
             (.cut 68 ⟨637085,812469,0,858592⟩ (.cut 79 ⟨606890,798215,0,861393⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf)
             (.cut 69 ⟨638666,808437,0,857144⟩ (.cut 79 ⟨607680,798215,0,860603⟩ .leaf .leaf .leaf .leaf) .leaf .leaf (.cut 65 ⟨655393,825164,0,839427⟩ .leaf .leaf .leaf .leaf)))
            (.edge 84
             (.cut 72 ⟨638023,799163,0,855502⟩ (.cut 79 ⟨607359,798215,0,860924⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf) (.cut 73 ⟨638940,795524,0,854417⟩ .leaf .leaf .leaf .leaf)))
           (.edge 86
            (.edge 101
             (.edge 107
              (.edge 162
               (.cut 66 ⟨643961,819347,0,852707⟩ (.cut 79 ⟨616709,798215,0,851574⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf) (.cut 66 ⟨644793,820178,0,851044⟩ .leaf .leaf .leaf .leaf))
              (.edge 106 (.cut 69 ⟨643335,811336,0,849576⟩ .leaf .leaf .leaf .leaf)
               (.cut 66 ⟨644797,820181,0,851037⟩ .leaf (.cut 76 ⟨635036,793207,0,849348⟩ .leaf .leaf .leaf .leaf) .leaf .leaf)))
             (.edge 107
              (.edge 162
               (.cut 67 ⟨645527,815299,0,851243⟩ (.cut 78 ⟨618172,800532,0,851470⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf) (.cut 67 ⟨646359,816130,0,849580⟩ .leaf .leaf .leaf .leaf))
              (.edge 106 (.cut 69 ⟨645355,810326,0,848566⟩ .leaf .leaf .leaf .leaf) (.cut 67 ⟨646363,816133,0,849573⟩ .leaf .leaf .leaf .leaf))))
            (.edge 107
             (.edge 162
              (.edge 84 (.cut 70 ⟨644839,805978,0,849554⟩ .leaf .leaf .leaf .leaf) (.cut 71 ⟨644444,802972,0,849102⟩ .leaf .leaf .leaf .leaf))
              (.edge 84 (.cut 70 ⟨645671,806809,0,847891⟩ .leaf .leaf .leaf .leaf) (.cut 71 ⟨644444,804219,0,847855⟩ .leaf .leaf .leaf .leaf)))
             (.edge 84 (.cut 70 ⟨645673,806813,0,847885⟩ .leaf .leaf .leaf .leaf) (.cut 71 ⟨644444,804224,0,847850⟩ .leaf .leaf .leaf .leaf)))))) .leaf))))))
   (.edge 230
    (.edge 14
     (.edge 160 (.edge 36 .leaf (.edge 107 .leaf (.edge 13 .leaf .leaf))) (.edge 8 .leaf (.edge 97 .leaf (.edge 29 .leaf .leaf))))
     (.edge 310 (.edge 59 .leaf .leaf)
      (.edge 57 (.edge 49 .leaf .leaf)
       (.edge 56 (.edge 3 .leaf .leaf) (.edge 237 (.edge 9 .leaf .leaf) (.edge 54 .leaf .leaf))))))
    (.edge 48
     (.edge 310 (.edge 59 .leaf .leaf) (.edge 57 .leaf (.edge 56 .leaf (.edge 54 .leaf .leaf))))
     (.edge 2
      (.edge 22 (.edge 30 (.edge 126 .leaf .leaf) (.edge 126 .leaf .leaf)) (.edge 17 (.edge 126 .leaf .leaf) .leaf)) (.edge 1 .leaf .leaf)))))

private theorem checked3021 :
    Branch.checkWith profiles rows3021 ⟨3,0,2,1⟩ edgesUsed aux3021 tree3021 = true := by
  decide +kernel

def remaining3 : List Quad := [
  ⟨0,1,3,2⟩, ⟨0,2,3,1⟩, ⟨0,3,1,2⟩]

theorem remaining3_length : remaining3.length = 3 := by decide +kernel

theorem remaining3_nodup : remaining3.Nodup := by decide +kernel

theorem remaining3_subset {q : Quad} (hq : q ∈ remaining3) : q ∈ remaining4 := by
  have h : ∀ p ∈ remaining3, p ∈ remaining4 := by decide +kernel
  exact h q hq

theorem mem_remaining3 {n j : ℕ} (hij : 9 < j) (hj : j ≤ n/2) {pos : ℕ → ℕ}
    (ht : ∀ p, pos p < 9) (hd : ∀ p, top n 9 p ∣ n-pos p)
    (hbad : ¬∃ q : ℕ, q.Prime ∧ 9 ≤ q ∧ q ∣ Nat.gcd (n.choose 9) (n.choose j))
    (hr : NineRestrictions n) : Quad.pack pos ∈ remaining3 := by
  have hn14 : 14 ≤ n := by omega
  have hn9 : 9 ≤ n := le_trans (by decide) hn14
  have hfs : ∀ f ∈ profiles, f.bound n pos :=
    List.forall_mem_cons.mpr ⟨P54.bound hij hj ht hd hbad,
      List.forall_mem_cons.mpr ⟨P99.bound hij hj ht hd hbad,
        List.forall_mem_cons.mpr ⟨P164.bound hij hj ht hd hbad, by simp⟩⟩⟩
  have he : Holds n edgesUsed :=
    holds_append (PairBounds.verified hr.1 hn14) <|
        holds_append (MoreEdges.verified hr.1 hn14) (Multi.baseEdges_hold hr.1 hn14)
  have hc : ∀ p ∈ remaining4,
      p ≠ ⟨3,0,2,1⟩ →
      p ∈ remaining3 := by decide +kernel
  have ha : Combine.RowsHold (levels n) aux3021 :=
    Combine.RowsHold.cons (Gain.cut0_holds hr.1 hn9) <|
    Combine.RowsHold.cons (Gain.cut2_holds hr.1 hn9) <|
    Combine.RowsHold.cons (Gain.cut3_holds hr.1 hn9) <|
    Combine.RowsHold.cons (Gain.cut4_holds hr.1 hn9) <|
    Combine.RowsHold.cons (Gain.cut5_holds hr.1 hn9) <|
    Combine.RowsHold.cons (Gain.cut6_holds hr.1 hn9) <|
    Combine.RowsHold.cons (Gain.cut7_holds hr.1 hn9) <|
    Combine.RowsHold.cons (Gain.cut8_holds hr.1 hn9) <|
    Combine.RowsHold.cons (Gain.cut9_holds hr.1 hn9) <|
    Combine.RowsHold.cons (Gain.cut84_holds hr.1 hn9) <|
    Combine.RowsHold.cons (Gain.cut88_holds hr.1 hn9) <|
    Combine.RowsHold.cons (Gain.cut96_holds hr.1 hn9) <|
    Combine.RowsHold.cons (Gain.cut98_holds hr.1 hn9) <|
    Combine.RowsHold.cons (Gain.cut99_holds hr.1 hn9) <|
    Combine.RowsHold.cons (Gain.cut100_holds hr.1 hn9) <|
    Combine.RowsHold.cons (Gain.cut102_holds hr.1 hn9) <|
    Combine.RowsHold.cons (Gain.cut103_holds hr.1 hn9) <|
    Combine.RowsHold.cons (Gain.cut104_holds hr.1 hn9) <|
    Combine.RowsHold.cons (Gain.cut105_holds hr.1 hn9) <|
    Combine.RowsHold.cons (Gain.cut106_holds hr.1 hn9) <|
    Combine.RowsHold.cons (Gain.cut107_holds hr.1 hn9) <|
    Combine.RowsHold.cons (Gain.cut108_holds hr.1 hn9) <|
    Combine.RowsHold.cons (Gain.cut109_holds hr.1 hn9) <|
    Combine.RowsHold.cons (Gain.cut110_holds hr.1 hn9) <|
    Combine.RowsHold.cons (Gain.cut111_holds hr.1 hn9) <|
    Combine.RowsHold.cons (Gain.cut112_holds hr.1 hn9) <|
    Combine.RowsHold.cons (Gain.cut113_holds hr.1 hn9) <|
    Combine.RowsHold.cons (Gain.cut114_holds hr.1 hn9) <|
    Combine.RowsHold.cons (Gain.cut115_holds hr.1 hn9) <|
    Combine.RowsHold.cons (Gain.cut116_holds hr.1 hn9) <|
    Combine.RowsHold.cons (Gain.cut117_holds hr.1 hn9) <|
    Combine.RowsHold.cons (Gain.cut118_holds hr.1 hn9) <|
    Combine.RowsHold.cons (Gain.cut119_holds hr.1 hn9) <|
    Combine.RowsHold.cons (Gain.cut120_holds hr.1 hn9) <|
    Combine.RowsHold.nil _
  exact hc _ (mem_remaining4 hij hj ht hd hbad hr)
    (Branch.excludeWith hn14 ht hd hr hfs valid3021 he ha checked3021)

end Erdos699.Peaks.Nine.Portfolio
