module

public import Erdos699.NineCase3120
public import Erdos699.NineCase2031Rows1
public import Erdos699.NineCase2031Rows2

/-!
# Exclusion of the permutation (2, 0, 3, 1)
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

private def aux2031 : List Combine.Row := [Gain.cut0, Gain.cut2, Gain.cut3, Gain.cut4, Gain.cut5, Gain.cut6, Gain.cut7, Gain.cut8, Gain.cut9]

private def rows2031 : List Joint := [Nine.Rows.s2, Nine.Rows.s4, Nine.Rows.s5, Nine.Rows.u2, Nine.Rows.u7, Nine.Rows.v1, Nine.Rows.v2, Nine.Rows.v3, Nine.Rows.v4, Nine.Rows.v13, Nine.Rows.v60, Nine.Rows.v71, Nine.Rows.c2031r1, Nine.Rows.c2031r2, Nine.Rows.c2031r3, Nine.Rows.c2031r4, Nine.Rows.c2031r5, Nine.Rows.c2031r6, Nine.Rows.c2031r7, Nine.Rows.c2031r8, Nine.Rows.c2031r9, Nine.Rows.c2031r10, Nine.Rows.c2031r11, Nine.Rows.c2031r12, Nine.Rows.c2031r13, Nine.Rows.c2031r14, Nine.Rows.c2031r15, Nine.Rows.c2031r16, Nine.Rows.c2031r17, Nine.Rows.c2031r18, Nine.Rows.c2031r19, Nine.Rows.c2031r20, Nine.Rows.c2031r21, Nine.Rows.c2031r22, Nine.Rows.c2031r23, Nine.Rows.c2031r24, Nine.Rows.c2031r25, Nine.Rows.c2031r26, Nine.Rows.c2031r27, Nine.Rows.c2031r28, Nine.Rows.c2031r29, Nine.Rows.c2031r30, Nine.Rows.c2031r31, Nine.Rows.c2031r32, Nine.Rows.c2031r33, Nine.Rows.c2031r34, Nine.Rows.c2031r35, Nine.Rows.c2031r36, Nine.Rows.c2031r37]

private theorem valid2031 : Multi.Verified rows2031 :=
  List.forall_mem_cons.mpr ⟨⟨Nine.Rows.s2_numeric, Nine.Rows.s2_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.s4_numeric, Nine.Rows.s4_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.s5_numeric, Nine.Rows.s5_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.u2_numeric, Nine.Rows.u2_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.u7_numeric, Nine.Rows.u7_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v1_numeric, Nine.Rows.v1_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v2_numeric, Nine.Rows.v2_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v3_numeric, Nine.Rows.v3_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v4_numeric, Nine.Rows.v4_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v13_numeric, Nine.Rows.v13_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v60_numeric, Nine.Rows.v60_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v71_numeric, Nine.Rows.v71_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c2031r1_numeric, Nine.Rows.c2031r1_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c2031r2_numeric, Nine.Rows.c2031r2_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c2031r3_numeric, Nine.Rows.c2031r3_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c2031r4_numeric, Nine.Rows.c2031r4_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c2031r5_numeric, Nine.Rows.c2031r5_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c2031r6_numeric, Nine.Rows.c2031r6_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c2031r7_numeric, Nine.Rows.c2031r7_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c2031r8_numeric, Nine.Rows.c2031r8_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c2031r9_numeric, Nine.Rows.c2031r9_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c2031r10_numeric, Nine.Rows.c2031r10_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c2031r11_numeric, Nine.Rows.c2031r11_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c2031r12_numeric, Nine.Rows.c2031r12_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c2031r13_numeric, Nine.Rows.c2031r13_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c2031r14_numeric, Nine.Rows.c2031r14_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c2031r15_numeric, Nine.Rows.c2031r15_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c2031r16_numeric, Nine.Rows.c2031r16_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c2031r17_numeric, Nine.Rows.c2031r17_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c2031r18_numeric, Nine.Rows.c2031r18_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c2031r19_numeric, Nine.Rows.c2031r19_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c2031r20_numeric, Nine.Rows.c2031r20_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c2031r21_numeric, Nine.Rows.c2031r21_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c2031r22_numeric, Nine.Rows.c2031r22_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c2031r23_numeric, Nine.Rows.c2031r23_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c2031r24_numeric, Nine.Rows.c2031r24_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c2031r25_numeric, Nine.Rows.c2031r25_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c2031r26_numeric, Nine.Rows.c2031r26_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c2031r27_numeric, Nine.Rows.c2031r27_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c2031r28_numeric, Nine.Rows.c2031r28_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c2031r29_numeric, Nine.Rows.c2031r29_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c2031r30_numeric, Nine.Rows.c2031r30_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c2031r31_numeric, Nine.Rows.c2031r31_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c2031r32_numeric, Nine.Rows.c2031r32_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c2031r33_numeric, Nine.Rows.c2031r33_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c2031r34_numeric, Nine.Rows.c2031r34_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c2031r35_numeric, Nine.Rows.c2031r35_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c2031r36_numeric, Nine.Rows.c2031r36_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c2031r37_numeric, Nine.Rows.c2031r37_common⟩,
    by simp⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def tree2031 : Branch.Tree :=
  (.edge 103
   (.edge 28
    (.edge 14 (.edge 160 .leaf (.edge 8 .leaf .leaf)) (.edge 102 .leaf (.edge 57 .leaf .leaf)))
    (.edge 308
     (.edge 38
      (.edge 36
       (.edge 81
        (.edge 100 .leaf (.cut 9 ⟨601900,258858,0,901860⟩ (.combine 2 2 [(169,23)]) .leaf .leaf .leaf))
        (.edge 63
         (.edge 34 .leaf
          (.edge 84
           (.edge 86 (.cut 18 ⟨633795,264191,0,787001⟩ .leaf .leaf .leaf .leaf) (.cut 18 ⟨633795,264191,0,787001⟩ .leaf .leaf .leaf .leaf)) .leaf)) .leaf))
       (.edge 63
        (.edge 162
         (.edge 34
          (.edge 33
           (.cut 7 ⟨611216,251796,0,874129⟩ (.cut 31 ⟨584505,240653,0,881313⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf) (.cut 10 ⟨621737,258773,0,855450⟩ .leaf .leaf .leaf .leaf))
          (.edge 33
           (.edge 84
            (.edge 86
             (.cut 18 ⟨633795,264191,0,787001⟩ (.cut 25 ⟨602649,250344,0,812938⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf)
             (.cut 18 ⟨633795,264191,0,787001⟩ (.cut 25 ⟨602649,250344,0,812938⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf))
            (.cut 7 ⟨635462,251796,0,862006⟩ (.cut 25 ⟨602649,250344,0,812938⟩ .leaf .leaf .leaf .leaf) .leaf .leaf (.cut 52 ⟨651320,807905,0,825018⟩ .leaf .leaf .leaf .leaf)))
           (.edge 84
            (.edge 86 (.cut 18 ⟨633795,264191,0,787001⟩ .leaf .leaf .leaf .leaf) (.cut 18 ⟨633795,264191,0,787001⟩ .leaf .leaf .leaf .leaf)) (.cut 52 ⟨651320,807905,0,825018⟩ .leaf .leaf .leaf .leaf))))
         (.edge 31
          (.edge 84
           (.edge 86
            (.edge 107 (.cut 18 ⟨633795,264191,0,787001⟩ .leaf .leaf .leaf .leaf)
             (.cut 18 ⟨633795,264191,0,787001⟩
              (.cut 25 ⟨602649,250344,0,812938⟩ (.cut 21 ⟨582681,246733,0,842836⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf) .leaf .leaf .leaf))
            (.edge 107 (.cut 18 ⟨633795,264191,0,787001⟩ .leaf .leaf .leaf .leaf)
             (.cut 18 ⟨633795,264191,0,787001⟩
              (.cut 25 ⟨602649,250344,0,812938⟩ (.cut 21 ⟨582681,246733,0,842836⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf) .leaf .leaf .leaf)))
           (.edge 107 (.cut 52 ⟨651320,807905,0,825018⟩ .leaf .leaf .leaf .leaf)
            (.cut 52 ⟨651320,807905,0,825018⟩
             (.cut 10 ⟨627545,258773,0,852546⟩ (.cut 21 ⟨590266,246733,0,839043⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf) (.cut 8 ⟨657491,264053,0,857703⟩ .leaf .leaf .leaf .leaf) .leaf .leaf)))
          (.edge 5
           (.edge 13
            (.cut 10 ⟨651641,258773,0,840498⟩ (.cut 18 ⟨633795,264191,0,787001⟩ .leaf .leaf .leaf .leaf) .leaf .leaf (.cut 21 ⟨622686,246733,0,822833⟩ .leaf .leaf .leaf .leaf))
            (.edge 45
             (.cut 10 ⟨653071,258773,0,839783⟩ (.cut 18 ⟨633795,264191,0,787001⟩ .leaf .leaf .leaf .leaf) .leaf .leaf (.cut 21 ⟨622686,246733,0,822833⟩ .leaf .leaf .leaf .leaf))
             (.cut 10 ⟨653071,258773,0,839783⟩ (.cut 18 ⟨633795,264191,0,787001⟩ .leaf .leaf .leaf .leaf) .leaf .leaf (.cut 21 ⟨622686,246733,0,822833⟩ .leaf .leaf .leaf .leaf))))
           (.edge 84
            (.edge 86
             (.cut 18 ⟨633795,264191,0,787001⟩
              (.cut 25 ⟨602649,250344,0,812938⟩ (.cut 21 ⟨582681,246733,0,842836⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf) .leaf .leaf .leaf)
             (.cut 18 ⟨633795,264191,0,787001⟩
              (.cut 25 ⟨602649,250344,0,812938⟩ (.cut 21 ⟨582681,246733,0,842836⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf) .leaf .leaf .leaf))
            (.cut 52 ⟨651320,807905,0,825018⟩
             (.cut 18 ⟨633795,264191,0,787001⟩ (.cut 25 ⟨602649,250344,0,812938⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf) (.cut 10 ⟨651641,258773,0,840498⟩ .leaf .leaf .leaf .leaf) .leaf (.cut 52 ⟨653061,819429,0,811753⟩ .leaf .leaf .leaf .leaf)))))) .leaf))
      (.edge 8
       (.edge 94
        (.edge 63
         (.edge 5
          (.edge 160
           (.edge 46
            (.cut 52 ⟨653061,806164,0,825018⟩
             (.cut 18 ⟨633795,264191,0,787001⟩ (.cut 25 ⟨602649,250344,0,812938⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf) (.cut 10 ⟨653071,258773,0,839783⟩ .leaf .leaf .leaf .leaf) .leaf (.cut 18 ⟨636661,264191,0,785568⟩ .leaf .leaf .leaf .leaf))
            (.cut 21 ⟨622686,246733,0,822833⟩ .leaf .leaf .leaf (.cut 18 ⟨638117,264191,0,784840⟩ .leaf .leaf .leaf .leaf)))
           (.cut 52 ⟨653061,813948,0,817234⟩ (.cut 18 ⟨633795,264191,0,787001⟩ .leaf .leaf .leaf .leaf) (.cut 18 ⟨636073,264191,0,785862⟩ .leaf .leaf .leaf .leaf) .leaf (.cut 25 ⟨631797,250344,0,798364⟩ .leaf .leaf .leaf .leaf)))
          (.edge 84
           (.edge 86
            (.cut 18 ⟨633795,264191,0,787001⟩ (.cut 25 ⟨602649,250344,0,812938⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf)
            (.cut 18 ⟨633795,264191,0,787001⟩ (.cut 25 ⟨602649,250344,0,812938⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf))
           (.cut 52 ⟨651320,807905,0,825018⟩
            (.cut 18 ⟨633795,264191,0,787001⟩ (.cut 25 ⟨602649,250344,0,812938⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf) (.cut 10 ⟨653071,258773,0,839783⟩ .leaf .leaf .leaf .leaf) .leaf (.cut 52 ⟨653061,819429,0,811753⟩ .leaf .leaf .leaf .leaf)))) .leaf)
        (.edge 63
         (.edge 5
          (.edge 40
           (.edge 42
            (.edge 43
             (.edge 11
              (.edge 232 (.combine 2 2 [(127,4),(169,18)])
               (.cut 18 ⟨642325,264191,0,782736⟩ (.combine 2 2 [(211,28),(169,25)]) .leaf .leaf .leaf))
              (.edge 232 (.cut 18 ⟨641643,264191,0,783077⟩ .leaf .leaf .leaf .leaf)
               (.cut 18 ⟨642325,264191,0,782736⟩ (.combine 2 2 [(211,29),(169,25)]) .leaf .leaf .leaf)))
             (.edge 232 (.cut 18 ⟨641643,264191,0,783077⟩ .leaf .leaf .leaf .leaf)
              (.cut 18 ⟨642325,264191,0,782736⟩ (.combine 2 2 [(211,27),(169,25)]) .leaf .leaf .leaf)))
            (.edge 16
             (.edge 232 (.cut 18 ⟨641643,264191,0,783077⟩ .leaf .leaf .leaf .leaf)
              (.cut 18 ⟨642325,264191,0,782736⟩ (.combine 2 2 [(211,27),(169,25)]) .leaf .leaf (.combine 2 2 [(211,27),(169,18)])))
             (.edge 232 (.cut 18 ⟨641643,264191,0,783077⟩ .leaf .leaf .leaf .leaf)
              (.cut 18 ⟨642325,264191,0,782736⟩ (.combine 2 2 [(211,27),(169,25)]) .leaf .leaf (.combine 2 2 [(211,27),(169,18)])))))
           (.edge 52
            (.edge 15
             (.edge 232 (.cut 18 ⟨641643,264191,0,783077⟩ .leaf .leaf .leaf .leaf)
              (.cut 18 ⟨642325,264191,0,782736⟩ (.combine 2 2 [(211,27),(169,25)]) .leaf .leaf (.combine 2 2 [(211,27),(169,18)])))
             (.edge 232 (.cut 18 ⟨641643,264191,0,783077⟩ (.combine 2 2 [(169,25)]) .leaf .leaf .leaf)
              (.cut 18 ⟨642325,264191,0,782736⟩ (.combine 2 2 [(211,27),(169,25)]) .leaf .leaf (.combine 2 2 [(211,27),(169,18)]))))
            (.edge 232
             (.cut 18 ⟨641643,264191,0,783077⟩ (.combine 2 2 [(211,24),(169,25)]) .leaf .leaf .leaf)
             (.cut 18 ⟨642325,264191,0,782736⟩ (.cut 25 ⟨626711,250344,0,800907⟩ .leaf .leaf .leaf .leaf) .leaf .leaf (.cut 27 ⟨0,810016,599143,0⟩ .leaf .leaf (.combine 2 2 [(211,24),(169,18)]) .leaf)))))
          (.edge 84
           (.edge 86
            (.cut 18 ⟨639643,264191,0,784077⟩ (.combine 2 2 [(211,24),(169,25)]) .leaf .leaf .leaf) (.cut 18 ⟨640309,264191,0,783744⟩ .leaf .leaf .leaf .leaf)) (.cut 52 ⟨653061,823166,0,808016⟩ .leaf .leaf .leaf .leaf))) .leaf))
       (.edge 108
        (.edge 63
         (.edge 75 .leaf (.edge 76 (.combine 2 1 [(126,16),(64,4)]) (.combine 2 1 [(126,17),(64,4)]))) .leaf)
        (.edge 11 (.edge 63 (.combine 2 1 [(126,15),(64,4)]) .leaf) (.edge 63 (.edge 5 (.edge 15 .leaf .leaf) .leaf) .leaf)))))
     (.edge 111
      (.edge 81
       (.edge 100
        (.edge 83
         (.cut 19 ⟨566409,247929,0,930301⟩ (.cut 30 ⟨507387,229434,0,940981⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf)
         (.cut 22 ⟨588562,260296,0,909656⟩
          (.cut 23 ⟨554449,238496,0,923092⟩ .leaf .leaf .leaf (.cut 36 ⟨555557,230477,0,890087⟩ .leaf .leaf .leaf .leaf)) .leaf .leaf (.cut 53 ⟨593690,867661,0,867236⟩ .leaf .leaf .leaf .leaf)))
        (.edge 4
         (.edge 36
          (.cut 9 ⟨601900,258858,0,901860⟩
           (.cut 33 ⟨571923,241601,0,906092⟩ .leaf .leaf .leaf
            (.cut 37 ⟨579177,239810,0,883369⟩ (.combine 2 1 [(127,53),(21,32)]) .leaf .leaf .leaf)) .leaf .leaf
           (.cut 8 ⟨613799,264053,0,879549⟩
            (.cut 7 ⟨594450,251796,0,882512⟩ (.cut 37 ⟨577031,239810,0,884442⟩ .leaf .leaf .leaf .leaf) .leaf .leaf (.cut 21 ⟨582681,246733,0,842836⟩ .leaf .leaf .leaf .leaf)) .leaf .leaf (.cut 25 ⟨602649,250344,0,812938⟩ .leaf .leaf .leaf .leaf)))
          (.edge 10
           (.edge 33
            (.cut 7 ⟨605216,251796,0,877129⟩
             (.cut 31 ⟨580505,240653,0,883313⟩
              (.cut 32 ⟨516395,204617,0,881076⟩ .leaf .leaf .leaf (.cut 34 ⟨568000,231110,0,868571⟩ .leaf .leaf .leaf .leaf)) .leaf .leaf
              (.cut 21 ⟨582681,246733,0,842836⟩ (.cut 34 ⟨567958,231110,0,868592⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf)) .leaf .leaf
             (.cut 25 ⟨602649,250344,0,812938⟩
              (.cut 21 ⟨582681,246733,0,842836⟩ (.cut 34 ⟨572082,231110,0,866530⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf) .leaf .leaf .leaf))
            (.edge 107
             (.edge 162
              (.cut 10 ⟨615735,258773,0,858451⟩
               (.cut 21 ⟨582681,246733,0,842836⟩
                (.cut 34 ⟨570950,231110,0,867096⟩ (.cut 34 ⟨565395,231110,0,869874⟩ .leaf .leaf .leaf .leaf) .leaf .leaf (.cut 42 ⟨578670,230881,0,863085⟩ .leaf .leaf .leaf .leaf)) .leaf .leaf (.cut 20 ⟨589927,846992,0,828067⟩ .leaf .leaf .leaf .leaf)) .leaf .leaf
               (.cut 25 ⟨602649,250344,0,812938⟩ (.cut 21 ⟨585582,246733,0,841385⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf))
              (.cut 10 ⟨617399,258773,0,857619⟩
               (.cut 21 ⟨583496,246733,0,842428⟩
                (.cut 34 ⟨573156,231110,0,865993⟩ (.cut 34 ⟨566264,231110,0,869439⟩ .leaf .leaf .leaf .leaf) .leaf .leaf (.cut 42 ⟨579948,230881,0,862446⟩ .leaf .leaf .leaf .leaf)) .leaf .leaf (.cut 25 ⟨602649,250344,0,812938⟩ .leaf .leaf .leaf .leaf)) .leaf .leaf
               (.cut 25 ⟨602649,250344,0,812938⟩ (.cut 21 ⟨586136,246733,0,841108⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf)))
             (.edge 106
              (.cut 10 ⟨617405,258773,0,857616⟩ (.cut 21 ⟨583506,246733,0,842423⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf)
              (.cut 10 ⟨617405,258773,0,857616⟩
               (.cut 21 ⟨583506,246733,0,842423⟩
                (.cut 34 ⟨573170,231110,0,865986⟩
                 (.cut 34 ⟨566280,231110,0,869431⟩ (.cut 41 ⟨553791,219435,0,869745⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf) .leaf .leaf
                 (.cut 42 ⟨579960,230881,0,862440⟩
                  (.cut 47 ⟨577241,230076,0,863269⟩ (.cut 51 ⟨575272,229722,0,864019⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf) .leaf .leaf
                  (.cut 20 ⟨580156,856763,0,828067⟩ .leaf (.cut 50 ⟨577751,231408,0,856686⟩ .leaf .leaf .leaf .leaf) .leaf .leaf))) .leaf .leaf (.cut 25 ⟨602649,250344,0,812938⟩ .leaf .leaf .leaf .leaf)) .leaf .leaf
               (.cut 25 ⟨602649,250344,0,812938⟩ (.cut 21 ⟨586138,246733,0,841107⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf)))))
           (.edge 35
            (.cut 7 ⟨605216,251796,0,877129⟩
             (.cut 31 ⟨580505,240653,0,883313⟩
              (.cut 32 ⟨516395,204617,0,881076⟩ .leaf .leaf .leaf (.cut 34 ⟨568000,231110,0,868571⟩ .leaf .leaf .leaf .leaf)) .leaf .leaf
              (.cut 21 ⟨582681,246733,0,842836⟩ (.cut 34 ⟨567958,231110,0,868592⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf)) .leaf .leaf
             (.cut 25 ⟨602649,250344,0,812938⟩
              (.cut 21 ⟨582681,246733,0,842836⟩ (.cut 34 ⟨572082,231110,0,866530⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf) .leaf .leaf .leaf))
            (.cut 7 ⟨605216,251796,0,877129⟩
             (.cut 31 ⟨580505,240653,0,883313⟩ (.cut 32 ⟨516395,204617,0,881076⟩ .leaf .leaf .leaf .leaf) .leaf .leaf
              (.cut 20 ⟨583511,853408,0,828067⟩ (.cut 34 ⟨568512,231110,0,868315⟩ .leaf .leaf .leaf .leaf) (.cut 21 ⟨582681,246733,0,842836⟩ .leaf .leaf .leaf .leaf) .leaf .leaf)) .leaf .leaf
             (.cut 25 ⟨602649,250344,0,812938⟩
              (.cut 20 ⟨582227,854692,0,828067⟩ .leaf (.cut 21 ⟨582681,246733,0,842836⟩ .leaf .leaf .leaf .leaf) .leaf .leaf) .leaf .leaf .leaf)))))
         (.edge 36
          (.cut 9 ⟨601900,258858,0,901860⟩
           (.cut 53 ⟨562079,870260,0,896248⟩
            (.cut 11 ⟨535301,216851,0,909293⟩
             (.cut 11 ⟨517449,216851,0,918219⟩ .leaf .leaf .leaf (.cut 32 ⟨504237,204617,0,887155⟩ .leaf .leaf .leaf .leaf)) .leaf .leaf
             (.cut 35 ⟨539009,887012,0,791965⟩ (.cut 32 ⟨512659,204617,0,882944⟩ .leaf .leaf .leaf .leaf) (.cut 32 ⟨516395,204617,0,881076⟩ .leaf .leaf .leaf .leaf) .leaf .leaf))
            (.cut 33 ⟨571923,241601,0,906092⟩ .leaf .leaf .leaf (.cut 37 ⟨579177,239810,0,883369⟩ .leaf .leaf .leaf .leaf)) .leaf
            (.cut 60 ⟨556379,878569,0,864737⟩
             (.cut 35 ⟨536159,889862,0,791965⟩ (.combine 2 2 [(211,38),(169,32)]) .leaf .leaf .leaf) (.cut 20 ⟨580125,856794,0,828067⟩ .leaf .leaf .leaf .leaf) .leaf .leaf)) .leaf .leaf
           (.cut 20 ⟨581474,855445,0,828067⟩
            (.cut 58 ⟨556093,884701,0,876480⟩
             (.cut 35 ⟨536016,890005,0,791965⟩ (.combine 2 2 [(211,38),(169,32)]) (.combine 2 2 [(211,43),(169,32)]) .leaf .leaf) .leaf .leaf .leaf) (.cut 8 ⟨613799,264053,0,879549⟩ .leaf .leaf .leaf .leaf) .leaf .leaf))
          (.cut 53 ⟨594234,868205,0,866148⟩
           (.cut 56 ⟨564534,880383,0,878326⟩
            (.cut 35 ⟨540237,885784,0,791965⟩
             (.cut 32 ⟨514323,204617,0,882112⟩ (.combine 2 2 [(211,38),(169,32)]) .leaf .leaf (.cut 38 ⟨0,888088,491947,0⟩ .leaf .leaf .leaf .leaf)) (.cut 32 ⟨516395,204617,0,881076⟩ .leaf .leaf .leaf .leaf) .leaf .leaf)
            (.cut 31 ⟨573183,240653,0,886974⟩
             (.cut 36 ⟨555349,230477,0,890191⟩ (.cut 32 ⟨516395,204617,0,881076⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf) .leaf .leaf
             (.cut 20 ⟨575385,861534,0,828067⟩ .leaf (.cut 20 ⟨584809,852110,0,828067⟩ .leaf .leaf .leaf .leaf) .leaf .leaf)) .leaf
            (.cut 20 ⟨560536,876383,0,828067⟩ (.cut 35 ⟨538238,887783,0,791965⟩ .leaf .leaf .leaf .leaf) (.cut 20 ⟨577385,859534,0,828067⟩ .leaf .leaf .leaf .leaf) .leaf .leaf))
           (.cut 7 ⟨605216,251796,0,877129⟩
            (.cut 31 ⟨580505,240653,0,883313⟩ (.cut 40 ⟨559423,228816,0,886944⟩ .leaf .leaf .leaf .leaf) .leaf .leaf (.cut 21 ⟨582681,246733,0,842836⟩ .leaf .leaf .leaf .leaf)) .leaf .leaf
            (.cut 25 ⟨602649,250344,0,812938⟩ (.cut 20 ⟨585681,851238,0,828067⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf)) .leaf
           (.cut 20 ⟨589750,863723,0,819790⟩
            (.cut 20 ⟨558294,878625,0,828067⟩ (.combine 2 1 [(42,38),(127,60),(21,20)]) .leaf .leaf .leaf) (.cut 25 ⟨602649,250344,0,812938⟩ .leaf .leaf .leaf .leaf) .leaf .leaf)))))
       (.edge 73
        (.edge 4
         (.edge 34
          (.edge 10
           (.edge 36
            (.edge 95
             (.cut 7 ⟨597146,251796,0,881164⟩ (.cut 31 ⟨565741,240653,0,890695⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf)
             (.edge 212
              (.cut 7 ⟨602550,251796,0,878462⟩ (.cut 31 ⟨572741,240653,0,887195⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf)
              (.cut 7 ⟨610290,251796,0,874592⟩ (.cut 31 ⟨582961,240653,0,882085⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf)))
            (.edge 33
             (.cut 7 ⟨611216,251796,0,874129⟩
              (.cut 31 ⟨584505,240653,0,881313⟩
               (.cut 31 ⟨566697,240653,0,890217⟩
                (.cut 36 ⟨551025,230477,0,892353⟩ .leaf .leaf .leaf
                 (.cut 45 ⟨560301,228065,0,885958⟩ (.cut 32 ⟨516395,204617,0,881076⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf)) .leaf .leaf
                (.cut 34 ⟨565395,231110,0,869874⟩ .leaf .leaf .leaf (.cut 46 ⟨577826,230408,0,863195⟩ .leaf .leaf .leaf .leaf))) .leaf .leaf
               (.cut 21 ⟨582681,246733,0,842836⟩
                (.cut 34 ⟨569292,231110,0,867925⟩ (.cut 34 ⟨565395,231110,0,869874⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf) .leaf .leaf .leaf)) .leaf .leaf
              (.cut 10 ⟨624867,258773,0,853885⟩
               (.cut 21 ⟨589942,246733,0,839205⟩
                (.cut 34 ⟨578922,231110,0,863110⟩ (.cut 34 ⟨571576,231110,0,866783⟩ .leaf .leaf .leaf .leaf) .leaf .leaf (.cut 21 ⟨582681,246733,0,842836⟩ .leaf .leaf .leaf .leaf)) .leaf .leaf .leaf) .leaf .leaf
               (.cut 52 ⟨631163,828062,0,825018⟩ (.cut 21 ⟨607636,246733,0,830358⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf)))
             (.edge 107
              (.edge 162
               (.cut 10 ⟨621737,258773,0,855450⟩
                (.cut 21 ⟨584724,246733,0,841814⟩
                 (.cut 34 ⟨572312,231110,0,866415⟩ (.cut 34 ⟨565395,231110,0,869874⟩ .leaf .leaf .leaf .leaf) .leaf .leaf (.cut 42 ⟨580486,230881,0,862177⟩ .leaf .leaf .leaf .leaf)) .leaf .leaf (.cut 25 ⟨602649,250344,0,812938⟩ .leaf .leaf .leaf .leaf)) .leaf .leaf
                (.cut 52 ⟨631163,828062,0,825018⟩
                 (.cut 21 ⟨606592,246733,0,830880⟩ (.cut 21 ⟨590212,246733,0,839070⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf) .leaf .leaf .leaf))
               (.cut 10 ⟨623399,258773,0,854619⟩
                (.cut 21 ⟨587496,246733,0,840428⟩
                 (.cut 34 ⟨575824,231110,0,864659⟩ (.cut 34 ⟨568042,231110,0,868550⟩ .leaf .leaf .leaf .leaf) .leaf .leaf
                  (.cut 20 ⟨582151,854768,0,828067⟩ .leaf
                  (.cut 21 ⟨582681,246733,0,842836⟩ (.cut 50 ⟨577079,231408,0,857022⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf) .leaf .leaf)) .leaf .leaf (.cut 25 ⟨602649,250344,0,812938⟩ .leaf .leaf .leaf .leaf)) .leaf .leaf
                (.cut 52 ⟨631163,828062,0,825018⟩
                 (.cut 21 ⟨607146,246733,0,830603⟩ (.cut 21 ⟨591134,246733,0,838609⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf) .leaf .leaf (.cut 18 ⟨633795,264191,0,787001⟩ .leaf .leaf .leaf .leaf))))
              (.edge 106
               (.cut 10 ⟨623407,258773,0,854615⟩ (.cut 21 ⟨587508,246733,0,840422⟩ .leaf .leaf .leaf .leaf) .leaf .leaf (.cut 52 ⟨633128,826097,0,825018⟩ .leaf .leaf .leaf .leaf))
               (.cut 10 ⟨623407,258773,0,854615⟩
                (.cut 21 ⟨587508,246733,0,840422⟩
                 (.cut 34 ⟨575838,231110,0,864652⟩
                  (.cut 34 ⟨568058,231110,0,868542⟩ (.cut 41 ⟨553791,219435,0,869745⟩ .leaf .leaf .leaf .leaf) .leaf .leaf (.cut 47 ⟨572789,230076,0,865495⟩ .leaf .leaf .leaf .leaf)) .leaf .leaf
                  (.cut 20 ⟨582157,854762,0,828067⟩
                  (.cut 20 ⟨579481,857438,0,828067⟩ (.cut 48 ⟨0,843710,543159,0⟩ .leaf .leaf .leaf .leaf) (.cut 50 ⟨577079,231408,0,857022⟩ .leaf .leaf .leaf .leaf) .leaf .leaf)
                  (.cut 21 ⟨582681,246733,0,842836⟩ (.cut 50 ⟨577079,231408,0,857022⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf) .leaf .leaf)) .leaf .leaf (.cut 25 ⟨602649,250344,0,812938⟩ .leaf .leaf .leaf .leaf)) .leaf .leaf
                (.cut 52 ⟨631163,828062,0,825018⟩
                 (.cut 21 ⟨607148,246733,0,830602⟩
                  (.cut 21 ⟨591138,246733,0,838607⟩ (.cut 21 ⟨582681,246733,0,842836⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf) .leaf .leaf .leaf) .leaf .leaf (.cut 18 ⟨633795,264191,0,787001⟩ .leaf .leaf .leaf .leaf)))))))
           (.edge 36
            (.edge 95
             (.cut 7 ⟨597146,251796,0,881164⟩ (.cut 31 ⟨565741,240653,0,890695⟩ .leaf .leaf .leaf .leaf) .leaf .leaf (.cut 25 ⟨602649,250344,0,812938⟩ .leaf .leaf .leaf .leaf))
             (.edge 212
              (.cut 7 ⟨602550,251796,0,878462⟩ (.cut 31 ⟨572741,240653,0,887195⟩ .leaf .leaf .leaf .leaf) .leaf .leaf (.cut 20 ⟨589927,846992,0,828067⟩ .leaf .leaf .leaf .leaf))
              (.cut 7 ⟨610290,251796,0,874592⟩
               (.cut 31 ⟨582961,240653,0,882085⟩ (.cut 36 ⟨560941,230477,0,887395⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf) .leaf .leaf
               (.cut 10 ⟨624559,258773,0,854039⟩ (.cut 21 ⟨589428,246733,0,839462⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf))))
            (.edge 35
             (.cut 7 ⟨611216,251796,0,874129⟩
              (.cut 31 ⟨584505,240653,0,881313⟩
               (.cut 31 ⟨566697,240653,0,890217⟩ (.cut 36 ⟨551025,230477,0,892353⟩ .leaf .leaf .leaf .leaf) .leaf .leaf (.cut 34 ⟨565395,231110,0,869874⟩ .leaf .leaf .leaf .leaf)) .leaf .leaf
               (.cut 21 ⟨582681,246733,0,842836⟩ (.cut 34 ⟨569292,231110,0,867925⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf)) .leaf .leaf
              (.cut 10 ⟨624867,258773,0,853885⟩
               (.cut 21 ⟨589942,246733,0,839205⟩ (.cut 34 ⟨578922,231110,0,863110⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf) .leaf .leaf (.cut 20 ⟨589927,846992,0,828067⟩ .leaf .leaf .leaf .leaf)))
             (.cut 7 ⟨611216,251796,0,874129⟩
              (.cut 31 ⟨584505,240653,0,881313⟩
               (.cut 31 ⟨566697,240653,0,890217⟩
                (.cut 36 ⟨551025,230477,0,892353⟩ (.combine 2 2 [(211,44),(169,32)]) .leaf .leaf .leaf) .leaf .leaf (.cut 34 ⟨565395,231110,0,869874⟩ .leaf .leaf .leaf .leaf)) .leaf .leaf
               (.cut 21 ⟨582681,246733,0,842836⟩ (.cut 34 ⟨569292,231110,0,867925⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf)) .leaf .leaf
              (.cut 10 ⟨624867,258773,0,853885⟩
               (.cut 21 ⟨589942,246733,0,839205⟩
                (.cut 20 ⟨575874,861045,0,828067⟩ .leaf (.cut 34 ⟨578922,231110,0,863110⟩ .leaf .leaf .leaf .leaf) .leaf .leaf) .leaf .leaf .leaf) .leaf .leaf
               (.cut 20 ⟨589927,848526,0,827300⟩ .leaf .leaf .leaf (.cut 35 ⟨564207,861814,0,791965⟩ .leaf .leaf .leaf .leaf)))))))
          (.edge 10
           (.edge 33
            (.cut 18 ⟨633795,264191,0,787001⟩
             (.cut 25 ⟨602649,250344,0,812938⟩
              (.cut 21 ⟨582681,246733,0,842836⟩
               (.cut 34 ⟨565395,231110,0,869874⟩
                (.cut 45 ⟨559943,228065,0,886137⟩ (.cut 32 ⟨516395,204617,0,881076⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf) .leaf .leaf (.cut 47 ⟨576463,230076,0,863658⟩ .leaf .leaf .leaf .leaf)) .leaf .leaf .leaf) .leaf .leaf .leaf) .leaf .leaf .leaf)
            (.edge 107
             (.edge 162
              (.cut 18 ⟨633795,264191,0,787001⟩
               (.cut 25 ⟨602649,250344,0,812938⟩
                (.cut 21 ⟨582681,246733,0,842836⟩
                 (.cut 34 ⟨570950,231110,0,867096⟩ (.cut 34 ⟨565395,231110,0,869874⟩ .leaf .leaf .leaf .leaf) .leaf .leaf (.cut 42 ⟨578670,230881,0,863085⟩ .leaf .leaf .leaf .leaf)) .leaf .leaf .leaf) .leaf .leaf .leaf) .leaf .leaf .leaf)
              (.cut 18 ⟨633795,264191,0,787001⟩
               (.cut 25 ⟨602649,250344,0,812938⟩
                (.cut 21 ⟨582681,246733,0,842836⟩
                 (.cut 34 ⟨572614,231110,0,866264⟩ (.cut 34 ⟨565902,231110,0,869620⟩ .leaf .leaf .leaf .leaf) .leaf .leaf (.cut 47 ⟨578871,230076,0,862454⟩ .leaf .leaf .leaf .leaf)) .leaf .leaf .leaf) .leaf .leaf .leaf) .leaf .leaf .leaf))
             (.edge 106
              (.cut 18 ⟨633795,264191,0,787001⟩
               (.cut 25 ⟨602649,250344,0,812938⟩ (.cut 21 ⟨582681,246733,0,842836⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf) .leaf .leaf .leaf)
              (.cut 18 ⟨633795,264191,0,787001⟩
               (.cut 25 ⟨602649,250344,0,812938⟩
                (.cut 21 ⟨582681,246733,0,842836⟩
                 (.cut 34 ⟨572620,231110,0,866261⟩
                  (.cut 34 ⟨565912,231110,0,869615⟩ (.cut 41 ⟨553791,219435,0,869745⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf) .leaf .leaf
                  (.cut 47 ⟨578873,230076,0,862453⟩ (.cut 51 ⟨576178,229722,0,863566⟩ .leaf .leaf .leaf .leaf) .leaf .leaf (.cut 50 ⟨577193,231408,0,856965⟩ .leaf .leaf .leaf .leaf))) .leaf .leaf .leaf) .leaf .leaf .leaf) .leaf .leaf .leaf))))
           (.edge 35
            (.cut 18 ⟨633795,264191,0,787001⟩
             (.cut 25 ⟨602649,250344,0,812938⟩
              (.cut 21 ⟨582681,246733,0,842836⟩ (.cut 34 ⟨565395,231110,0,869874⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf) .leaf .leaf .leaf) .leaf .leaf .leaf)
            (.cut 18 ⟨633795,264191,0,787001⟩
             (.cut 25 ⟨602649,250344,0,812938⟩
              (.cut 20 ⟨582227,854692,0,828067⟩ (.cut 34 ⟨565395,231110,0,869874⟩ .leaf .leaf .leaf .leaf) (.cut 21 ⟨582681,246733,0,842836⟩ .leaf .leaf .leaf .leaf) .leaf .leaf) .leaf .leaf .leaf) .leaf .leaf .leaf))))
         (.edge 37
          (.edge 36
           (.edge 95
            (.cut 53 ⟨590855,862857,0,874875⟩
             (.cut 53 ⟨559371,878599,0,890617⟩
              (.cut 35 ⟨537655,888366,0,791965⟩ (.cut 60 ⟨526282,898708,0,874695⟩ .leaf .leaf .leaf .leaf) (.cut 36 ⟨539512,230477,0,898110⟩ .leaf .leaf .leaf .leaf) .leaf .leaf) (.cut 36 ⟨557747,230477,0,888992⟩ .leaf .leaf .leaf .leaf) .leaf
              (.cut 60 ⟨556379,881385,0,861921⟩ (.combine 2 1 [(42,38),(148,59)]) .leaf .leaf .leaf))
             (.cut 7 ⟨597146,251796,0,881164⟩ (.cut 31 ⟨565741,240653,0,890695⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf) .leaf (.cut 20 ⟨586864,858867,0,823661⟩ .leaf .leaf .leaf .leaf))
            (.edge 212
             (.cut 53 ⟨594561,863552,0,870474⟩
              (.cut 55 ⟨564441,879962,0,886884⟩ (.cut 32 ⟨516395,204617,0,881076⟩ .leaf .leaf .leaf .leaf) (.cut 31 ⟨567415,240653,0,889858⟩ .leaf .leaf .leaf .leaf) .leaf (.cut 60 ⟨556379,883251,0,860055⟩ .leaf .leaf .leaf .leaf))
              (.cut 7 ⟨602550,251796,0,878462⟩ (.cut 31 ⟨572741,240653,0,887195⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf) .leaf (.cut 20 ⟨589927,860780,0,821173⟩ .leaf .leaf .leaf .leaf))
             (.edge 12
              (.cut 7 ⟨608624,251796,0,875425⟩
               (.cut 20 ⟨567731,869188,0,828067⟩
                (.cut 35 ⟨541835,884186,0,791965⟩ (.cut 32 ⟨514463,204617,0,882042⟩ .leaf .leaf .leaf .leaf) (.cut 32 ⟨516395,204617,0,881076⟩ .leaf .leaf .leaf .leaf) .leaf .leaf) (.cut 31 ⟨581849,240653,0,882641⟩ .leaf .leaf .leaf .leaf) .leaf .leaf) .leaf .leaf (.cut 20 ⟨589927,857478,0,822824⟩ .leaf .leaf .leaf .leaf))
              (.cut 7 ⟨610290,251796,0,874592⟩
               (.cut 31 ⟨582961,240653,0,882085⟩
                (.cut 36 ⟨560941,230477,0,887395⟩ (.cut 32 ⟨516395,204617,0,881076⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf) .leaf .leaf (.cut 20 ⟨577467,859452,0,828067⟩ .leaf .leaf .leaf .leaf)) .leaf .leaf (.cut 20 ⟨589927,846992,0,828067⟩ .leaf .leaf .leaf .leaf)))))
           (.edge 12
            (.cut 7 ⟨609550,251796,0,874962⟩
             (.cut 20 ⟨568194,868725,0,828067⟩
              (.cut 60 ⟨541551,883439,0,874695⟩
               (.cut 32 ⟨515199,204617,0,881674⟩ (.combine 2 2 [(211,38),(169,32)]) .leaf .leaf (.cut 38 ⟨0,888088,491947,0⟩ .leaf .leaf .leaf .leaf))
               (.cut 36 ⟨552023,230477,0,891854⟩ (.cut 32 ⟨516395,204617,0,881076⟩ .leaf .leaf .leaf .leaf) .leaf .leaf
                (.cut 60 ⟨554872,870118,0,874695⟩ (.cut 32 ⟨516395,204617,0,881076⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf)) .leaf (.cut 35 ⟨542067,883954,0,791965⟩ .leaf .leaf .leaf .leaf))
              (.cut 31 ⟨583393,240653,0,881869⟩
               (.cut 40 ⟨561349,228816,0,885981⟩ .leaf .leaf .leaf (.cut 34 ⟨566654,231110,0,869244⟩ .leaf .leaf .leaf .leaf)) .leaf .leaf (.cut 21 ⟨582681,246733,0,842836⟩ .leaf .leaf .leaf .leaf)) .leaf .leaf) .leaf .leaf
             (.cut 20 ⟨589927,857788,0,822669⟩
              (.cut 20 ⟨558382,878537,0,828067⟩ (.cut 38 ⟨0,888088,491947,0⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf) .leaf .leaf .leaf))
            (.cut 7 ⟨611216,251796,0,874129⟩
             (.cut 31 ⟨584505,240653,0,881313⟩
              (.cut 35 ⟨559126,866895,0,791965⟩
               (.cut 32 ⟨516395,204617,0,881076⟩ .leaf .leaf .leaf
                (.cut 35 ⟨546436,879585,0,791965⟩ (.combine 2 1 [(42,38),(148,60)]) .leaf .leaf .leaf))
               (.cut 31 ⟨566697,240653,0,890217⟩ (.cut 36 ⟨551025,230477,0,892353⟩ .leaf .leaf .leaf .leaf) .leaf .leaf (.cut 34 ⟨565395,231110,0,869874⟩ .leaf .leaf .leaf .leaf)) .leaf .leaf) .leaf .leaf
              (.cut 20 ⟨577930,858989,0,828067⟩
               (.cut 35 ⟨555838,870183,0,791965⟩ (.combine 2 1 [(42,38),(148,60)]) .leaf .leaf .leaf) (.cut 21 ⟨582681,246733,0,842836⟩ .leaf .leaf .leaf .leaf) .leaf .leaf)) .leaf .leaf (.cut 20 ⟨589927,846992,0,828067⟩ .leaf .leaf .leaf .leaf))))
          (.edge 34
           (.edge 36
            (.edge 95
             (.cut 7 ⟨597146,251796,0,881164⟩
              (.cut 31 ⟨565741,240653,0,890695⟩ (.cut 36 ⟨541005,230477,0,897363⟩ .leaf .leaf .leaf .leaf) .leaf .leaf (.cut 35 ⟨564207,861814,0,791965⟩ .leaf .leaf .leaf .leaf)) .leaf .leaf (.cut 20 ⟨589927,846992,0,828067⟩ .leaf .leaf .leaf .leaf))
             (.edge 212
              (.cut 7 ⟨602550,251796,0,878462⟩
               (.cut 31 ⟨572741,240653,0,887195⟩ (.cut 32 ⟨516395,204617,0,881076⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf) .leaf .leaf (.cut 20 ⟨589927,846992,0,828067⟩ .leaf .leaf .leaf .leaf))
              (.cut 7 ⟨610290,251796,0,874592⟩
               (.cut 31 ⟨582961,240653,0,882085⟩
                (.cut 36 ⟨560941,230477,0,887395⟩ (.cut 32 ⟨516395,204617,0,881076⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf) .leaf .leaf (.cut 20 ⟨580587,856332,0,828067⟩ .leaf .leaf .leaf .leaf)) .leaf .leaf (.cut 20 ⟨589927,846992,0,828067⟩ .leaf .leaf .leaf .leaf))))
            (.cut 7 ⟨611216,251796,0,874129⟩
             (.cut 31 ⟨584505,240653,0,881313⟩
              (.cut 31 ⟨566697,240653,0,890217⟩
               (.cut 36 ⟨551025,230477,0,892353⟩ (.cut 32 ⟨516395,204617,0,881076⟩ .leaf .leaf .leaf .leaf) .leaf .leaf
                (.cut 60 ⟨552826,872164,0,874695⟩ (.cut 32 ⟨516395,204617,0,881076⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf)) .leaf .leaf
               (.cut 35 ⟨562245,863776,0,791965⟩
                (.cut 60 ⟨550600,874390,0,874695⟩ (.cut 32 ⟨516395,204617,0,881076⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf) (.cut 34 ⟨565395,231110,0,869874⟩ .leaf .leaf .leaf .leaf) .leaf .leaf)) .leaf .leaf
              (.cut 20 ⟨581050,855869,0,828067⟩ .leaf (.cut 21 ⟨582681,246733,0,842836⟩ .leaf .leaf .leaf .leaf) .leaf .leaf)) .leaf .leaf (.cut 20 ⟨589927,846992,0,828067⟩ .leaf .leaf .leaf .leaf)))
           (.cut 20 ⟨589927,846992,0,828067⟩
            (.cut 20 ⟨570405,866514,0,828067⟩
             (.cut 35 ⟨555195,870826,0,791965⟩
              (.cut 41 ⟨544253,219435,0,874514⟩ (.cut 32 ⟨516395,204617,0,881076⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf) .leaf .leaf .leaf)
             (.cut 36 ⟨577469,230477,0,879131⟩ (.cut 34 ⟨565395,231110,0,869874⟩ .leaf .leaf .leaf .leaf) .leaf .leaf (.cut 20 ⟨580166,856753,0,828067⟩ .leaf .leaf .leaf .leaf)) .leaf .leaf)
            (.cut 18 ⟨633795,264191,0,787001⟩ (.cut 25 ⟨602649,250344,0,812938⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf) .leaf (.cut 18 ⟨633795,264191,0,787001⟩ .leaf .leaf .leaf .leaf)))))
        (.edge 63
         (.edge 34
          (.edge 36
           (.edge 95 (.cut 7 ⟨597146,251796,0,881164⟩ (.combine 2 2 [(169,26)]) .leaf .leaf .leaf)
            (.edge 212
             (.cut 7 ⟨602550,251796,0,878462⟩ (.cut 31 ⟨572741,240653,0,887195⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf) (.cut 7 ⟨610290,251796,0,874592⟩ .leaf .leaf .leaf .leaf)))
           (.edge 33
            (.cut 7 ⟨611216,251796,0,874129⟩
             (.cut 31 ⟨584505,240653,0,881313⟩
              (.cut 31 ⟨566697,240653,0,890217⟩ .leaf .leaf .leaf (.cut 34 ⟨565395,231110,0,869874⟩ .leaf .leaf .leaf .leaf)) .leaf .leaf (.cut 21 ⟨582681,246733,0,842836⟩ .leaf .leaf .leaf .leaf)) .leaf .leaf
             (.cut 10 ⟨624867,258773,0,853885⟩ (.cut 21 ⟨589942,246733,0,839205⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf))
            (.edge 107
             (.edge 162
              (.cut 10 ⟨621737,258773,0,855450⟩ (.cut 21 ⟨584724,246733,0,841814⟩ .leaf .leaf .leaf .leaf) .leaf .leaf (.cut 52 ⟨631163,828062,0,825018⟩ .leaf .leaf .leaf .leaf))
              (.cut 10 ⟨623399,258773,0,854619⟩ (.cut 21 ⟨587496,246733,0,840428⟩ .leaf .leaf .leaf .leaf) .leaf .leaf (.cut 52 ⟨631163,828062,0,825018⟩ .leaf .leaf .leaf .leaf)))
             (.edge 106
              (.cut 10 ⟨623407,258773,0,854615⟩ (.cut 21 ⟨587508,246733,0,840422⟩ .leaf .leaf .leaf .leaf) .leaf .leaf (.cut 52 ⟨633128,826097,0,825018⟩ .leaf .leaf .leaf .leaf))
              (.cut 10 ⟨623407,258773,0,854615⟩ (.cut 21 ⟨587508,246733,0,840422⟩ .leaf .leaf .leaf .leaf) .leaf .leaf (.cut 52 ⟨631163,828062,0,825018⟩ .leaf .leaf .leaf .leaf))))))
          (.edge 33
           (.edge 86
            (.edge 101
             (.cut 18 ⟨633795,264191,0,787001⟩
              (.cut 25 ⟨602649,250344,0,812938⟩
               (.cut 21 ⟨582681,246733,0,842836⟩ (.cut 34 ⟨565395,231110,0,869874⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf) .leaf .leaf .leaf) .leaf .leaf .leaf)
             (.cut 18 ⟨633795,264191,0,787001⟩
              (.cut 25 ⟨602649,250344,0,812938⟩ (.cut 21 ⟨582681,246733,0,842836⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf) .leaf .leaf .leaf))
            (.edge 84
             (.cut 18 ⟨633795,264191,0,787001⟩ (.cut 25 ⟨602649,250344,0,812938⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf)
             (.cut 7 ⟨635462,251796,0,862006⟩ (.cut 25 ⟨602649,250344,0,812938⟩ .leaf .leaf .leaf .leaf) .leaf .leaf (.cut 52 ⟨651320,807905,0,825018⟩ .leaf .leaf .leaf .leaf))))
           (.edge 86
            (.edge 101
             (.edge 107
              (.edge 162
               (.cut 18 ⟨633795,264191,0,787001⟩
                (.cut 25 ⟨602649,250344,0,812938⟩ (.cut 21 ⟨582681,246733,0,842836⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf) .leaf .leaf .leaf)
               (.cut 18 ⟨633795,264191,0,787001⟩
                (.cut 25 ⟨602649,250344,0,812938⟩ (.cut 21 ⟨582681,246733,0,842836⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf) .leaf .leaf .leaf))
              (.edge 106
               (.cut 18 ⟨633795,264191,0,787001⟩
                (.cut 25 ⟨602649,250344,0,812938⟩ (.cut 21 ⟨582681,246733,0,842836⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf) .leaf .leaf .leaf)
               (.cut 18 ⟨633795,264191,0,787001⟩
                (.cut 25 ⟨602649,250344,0,812938⟩ (.cut 21 ⟨582681,246733,0,842836⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf) .leaf .leaf .leaf)))
             (.edge 107
              (.edge 162
               (.cut 18 ⟨633795,264191,0,787001⟩
                (.cut 25 ⟨602649,250344,0,812938⟩ (.cut 21 ⟨582681,246733,0,842836⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf) .leaf .leaf .leaf)
               (.cut 18 ⟨633795,264191,0,787001⟩
                (.cut 25 ⟨602649,250344,0,812938⟩ (.cut 21 ⟨582681,246733,0,842836⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf) .leaf .leaf .leaf))
              (.edge 106
               (.cut 18 ⟨633795,264191,0,787001⟩
                (.cut 25 ⟨602649,250344,0,812938⟩ (.cut 21 ⟨582681,246733,0,842836⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf) .leaf .leaf .leaf)
               (.cut 18 ⟨633795,264191,0,787001⟩
                (.cut 25 ⟨602649,250344,0,812938⟩ (.cut 21 ⟨582681,246733,0,842836⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf) .leaf .leaf .leaf))))
            (.edge 107
             (.edge 162
              (.edge 84 (.cut 18 ⟨633795,264191,0,787001⟩ .leaf .leaf .leaf .leaf) (.cut 52 ⟨651320,807905,0,825018⟩ .leaf .leaf .leaf .leaf))
              (.edge 84 (.cut 18 ⟨633795,264191,0,787001⟩ .leaf .leaf .leaf .leaf) (.cut 52 ⟨651320,807905,0,825018⟩ .leaf .leaf .leaf .leaf)))
             (.edge 84
              (.cut 18 ⟨633795,264191,0,787001⟩
               (.cut 25 ⟨602649,250344,0,812938⟩ (.cut 21 ⟨582681,246733,0,842836⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf) .leaf .leaf .leaf)
              (.cut 52 ⟨651320,807905,0,825018⟩ (.cut 10 ⟨627545,258773,0,852546⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf)))))) .leaf)))
      (.edge 7
       (.edge 112
        (.edge 4
         (.edge 10
          (.edge 33
           (.cut 7 ⟨603318,251796,0,878078⟩
            (.cut 31 ⟨579673,240653,0,883729⟩
             (.cut 32 ⟨516395,204617,0,881076⟩ .leaf .leaf .leaf (.cut 34 ⟨567444,231110,0,868849⟩ .leaf .leaf .leaf .leaf)) .leaf .leaf
             (.cut 21 ⟨582681,246733,0,842836⟩ (.cut 34 ⟨567682,231110,0,868730⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf)) .leaf .leaf
            (.cut 21 ⟨592474,246733,0,837939⟩
             (.cut 21 ⟨582681,246733,0,842836⟩ (.cut 34 ⟨571448,231110,0,866847⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf) .leaf .leaf .leaf))
           (.edge 107
            (.edge 162
             (.cut 21 ⟨591976,246733,0,838188⟩
              (.cut 21 ⟨582681,246733,0,842836⟩
               (.cut 34 ⟨570950,231110,0,867096⟩ (.cut 34 ⟨565395,231110,0,869874⟩ .leaf .leaf .leaf .leaf) .leaf .leaf (.cut 42 ⟨578670,230881,0,863085⟩ .leaf .leaf .leaf .leaf)) .leaf .leaf .leaf) .leaf .leaf (.cut 25 ⟨605791,250344,0,811367⟩ .leaf .leaf .leaf .leaf))
             (.cut 21 ⟨593638,246733,0,837357⟩
              (.cut 20 ⟨585222,851697,0,828067⟩
               (.cut 34 ⟨574308,231110,0,865417⟩ (.cut 34 ⟨567032,231110,0,869055⟩ .leaf .leaf .leaf .leaf) .leaf .leaf
                (.cut 42 ⟨581482,230881,0,861679⟩ (.cut 47 ⟨578635,230076,0,862572⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf)) (.cut 21 ⟨582681,246733,0,842836⟩ .leaf .leaf .leaf .leaf) .leaf .leaf) .leaf .leaf (.cut 25 ⟨606345,250344,0,811090⟩ .leaf .leaf .leaf .leaf)))
            (.edge 106
             (.cut 21 ⟨593644,246733,0,837354⟩ (.cut 21 ⟨582681,246733,0,842836⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf)
             (.cut 21 ⟨593644,246733,0,837354⟩
              (.cut 20 ⟨585225,851694,0,828067⟩
               (.cut 34 ⟨574316,231110,0,865413⟩
                (.cut 34 ⟨567044,231110,0,869049⟩ (.cut 41 ⟨553791,219435,0,869745⟩ .leaf .leaf .leaf .leaf) .leaf .leaf (.cut 46 ⟨571582,230408,0,866317⟩ .leaf .leaf .leaf .leaf)) .leaf .leaf
                (.cut 42 ⟨581488,230881,0,861676⟩
                 (.cut 47 ⟨578643,230076,0,862568⟩ (.cut 48 ⟨0,843710,543159,0⟩ .leaf .leaf .leaf .leaf) .leaf .leaf (.cut 50 ⟨577079,231408,0,857022⟩ .leaf .leaf .leaf .leaf)) .leaf .leaf
                 (.cut 20 ⟨581015,855904,0,828067⟩ .leaf (.cut 50 ⟨579407,231408,0,855858⟩ .leaf .leaf .leaf .leaf) .leaf .leaf)))
               (.cut 21 ⟨582681,246733,0,842836⟩
                (.cut 34 ⟨572620,231110,0,866261⟩ (.cut 34 ⟨565912,231110,0,869615⟩ .leaf .leaf .leaf .leaf) .leaf .leaf
                 (.cut 47 ⟨578873,230076,0,862453⟩ (.combine 2 2 [(211,48),(169,49)]) .leaf .leaf (.combine 2 2 [(211,48),(169,50)]))) .leaf .leaf .leaf) .leaf .leaf) .leaf .leaf (.cut 25 ⟨606347,250344,0,811089⟩ .leaf .leaf .leaf .leaf)))))
          (.edge 35
           (.cut 7 ⟨603318,251796,0,878078⟩
            (.cut 31 ⟨579673,240653,0,883729⟩
             (.cut 32 ⟨516395,204617,0,881076⟩ .leaf .leaf .leaf (.cut 34 ⟨567444,231110,0,868849⟩ .leaf .leaf .leaf .leaf)) .leaf .leaf
             (.cut 21 ⟨582681,246733,0,842836⟩ (.cut 34 ⟨567682,231110,0,868730⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf)) .leaf .leaf
            (.cut 21 ⟨592474,246733,0,837939⟩
             (.cut 21 ⟨582681,246733,0,842836⟩ (.cut 34 ⟨571448,231110,0,866847⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf) .leaf .leaf .leaf))
           (.cut 7 ⟨603318,251796,0,878078⟩
            (.cut 31 ⟨579673,240653,0,883729⟩ (.cut 32 ⟨516395,204617,0,881076⟩ .leaf .leaf .leaf .leaf) .leaf .leaf
             (.cut 20 ⟨582562,854357,0,828067⟩ (.cut 34 ⟨567602,231110,0,868770⟩ .leaf .leaf .leaf .leaf) (.cut 21 ⟨582681,246733,0,842836⟩ .leaf .leaf .leaf .leaf) .leaf .leaf)) .leaf .leaf
            (.cut 21 ⟨592474,246733,0,837939⟩
             (.cut 20 ⟨577140,859779,0,828067⟩ .leaf (.cut 21 ⟨582681,246733,0,842836⟩ .leaf .leaf .leaf .leaf) .leaf .leaf) .leaf .leaf (.cut 25 ⟨605957,250344,0,811284⟩ .leaf .leaf .leaf .leaf)))))
         (.cut 20 ⟨571725,865194,0,828067⟩
          (.cut 59 ⟨541764,896120,0,877412⟩
           (.cut 57 ⟨523536,907854,0,887868⟩
            (.cut 32 ⟨503623,204617,0,887462⟩
             (.cut 32 ⟨490349,204617,0,894099⟩ (.cut 38 ⟨0,896088,483947,0⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf) .leaf .leaf
             (.cut 38 ⟨0,896088,483947,0⟩ .leaf .leaf
              (.cut 32 ⟨516395,204617,0,881076⟩ (.combine 2 2 [(211,38),(169,32)]) .leaf .leaf .leaf) .leaf))
            (.cut 32 ⟨515775,204617,0,881386⟩ (.combine 2 2 [(211,38),(169,32)]) .leaf .leaf .leaf) .leaf
            (.cut 60 ⟨525288,903005,0,871392⟩
             (.cut 38 ⟨0,896088,483947,0⟩ .leaf .leaf
              (.cut 20 ⟨518063,918856,0,828067⟩ (.combine 2 2 [(211,38),(169,32)]) .leaf .leaf .leaf) .leaf) (.cut 38 ⟨0,884550,495485,0⟩ .leaf .leaf .leaf .leaf) .leaf (.cut 20 ⟨526301,910618,0,828067⟩ .leaf .leaf .leaf .leaf)))
           (.cut 36 ⟨554811,230477,0,890460⟩
            (.cut 32 ⟨516395,204617,0,881076⟩ .leaf .leaf .leaf (.combine 2 1 [(42,38),(148,60)])) .leaf .leaf
            (.cut 60 ⟨552185,876580,0,870920⟩
             (.cut 38 ⟨0,883226,496809,0⟩ .leaf (.cut 32 ⟨516395,204617,0,881076⟩ .leaf .leaf .leaf .leaf) .leaf .leaf) .leaf .leaf .leaf)) .leaf
           (.cut 35 ⟨535832,890189,0,791965⟩ (.cut 20 ⟨523335,913584,0,828067⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf))
          (.cut 7 ⟨603318,251796,0,878078⟩
           (.cut 31 ⟨579673,240653,0,883729⟩ (.cut 40 ⟨559303,228816,0,887004⟩ .leaf .leaf .leaf .leaf) .leaf .leaf (.cut 21 ⟨582681,246733,0,842836⟩ .leaf .leaf .leaf .leaf)) .leaf .leaf
           (.cut 21 ⟨592474,246733,0,837939⟩ (.cut 20 ⟨582099,854820,0,828067⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf)) .leaf .leaf))
        (.edge 72
         (.cut 55 ⟨569908,909558,0,851821⟩
          (.cut 20 ⟨520858,916061,0,828067⟩
           (.cut 32 ⟨501839,204617,0,888354⟩ (.cut 39 ⟨0,942152,0,884415⟩ .leaf .leaf .leaf .leaf) .leaf .leaf (.cut 20 ⟨501907,935012,0,828067⟩ .leaf .leaf .leaf .leaf)) .leaf .leaf .leaf) (.cut 53 ⟨592294,869239,0,867054⟩ .leaf .leaf .leaf .leaf) .leaf
          (.cut 25 ⟨602649,250344,0,812938⟩ (.cut 20 ⟨558061,920524,0,807234⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf))
         (.edge 93
          (.cut 55 ⟨569908,912608,0,848771⟩ (.cut 20 ⟨517808,919111,0,828067⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf)
          (.cut 54 ⟨574814,942204,0,849576⟩ (.cut 20 ⟨505866,931053,0,828067⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf))))
       (.edge 73
        (.edge 4
         (.edge 34
          (.edge 10
           (.edge 33
            (.cut 7 ⟨611650,251796,0,873912⟩
             (.cut 7 ⟨589342,251796,0,885066⟩
              (.cut 31 ⟨570355,240653,0,888388⟩
               (.cut 36 ⟨553897,230477,0,890917⟩ .leaf .leaf .leaf
                (.cut 32 ⟨516395,204617,0,881076⟩ .leaf .leaf .leaf (.cut 34 ⟨565395,231110,0,869874⟩ .leaf .leaf .leaf .leaf))) .leaf .leaf
               (.cut 36 ⟨579213,230477,0,878259⟩ (.cut 34 ⟨565395,231110,0,869874⟩ .leaf .leaf .leaf .leaf) .leaf .leaf
                (.cut 21 ⟨582681,246733,0,842836⟩ (.cut 34 ⟨571328,231110,0,866907⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf))) .leaf .leaf
              (.cut 21 ⟨582681,246733,0,842836⟩ (.cut 34 ⟨566790,231110,0,869176⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf)) .leaf .leaf
             (.cut 10 ⟨625013,258773,0,853812⟩
              (.cut 21 ⟨590184,246733,0,839084⟩
               (.cut 34 ⟨579228,231110,0,862957⟩ (.cut 34 ⟨571924,231110,0,866609⟩ .leaf .leaf .leaf .leaf) .leaf .leaf (.cut 21 ⟨582681,246733,0,842836⟩ .leaf .leaf .leaf .leaf)) .leaf .leaf .leaf) .leaf .leaf
              (.cut 52 ⟨631163,828062,0,825018⟩ (.cut 21 ⟨607684,246733,0,830334⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf)))
            (.edge 107
             (.edge 162
              (.cut 10 ⟨621737,258773,0,855450⟩
               (.cut 21 ⟨584724,246733,0,841814⟩
                (.cut 34 ⟨572312,231110,0,866415⟩ (.cut 34 ⟨565395,231110,0,869874⟩ .leaf .leaf .leaf .leaf) .leaf .leaf (.cut 42 ⟨580486,230881,0,862177⟩ .leaf .leaf .leaf .leaf)) .leaf .leaf (.cut 25 ⟨602649,250344,0,812938⟩ .leaf .leaf .leaf .leaf)) .leaf .leaf
               (.cut 52 ⟨631163,828062,0,825018⟩
                (.cut 21 ⟨606592,246733,0,830880⟩ (.cut 21 ⟨590212,246733,0,839070⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf) .leaf .leaf .leaf))
              (.cut 10 ⟨623399,258773,0,854619⟩
               (.cut 21 ⟨587496,246733,0,840428⟩
                (.cut 34 ⟨575824,231110,0,864659⟩ (.cut 34 ⟨568042,231110,0,868550⟩ .leaf .leaf .leaf .leaf) .leaf .leaf
                 (.cut 20 ⟨582151,854768,0,828067⟩ .leaf
                  (.cut 21 ⟨582681,246733,0,842836⟩ (.cut 50 ⟨577079,231408,0,857022⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf) .leaf .leaf)) .leaf .leaf (.cut 25 ⟨602649,250344,0,812938⟩ .leaf .leaf .leaf .leaf)) .leaf .leaf
               (.cut 52 ⟨631163,828062,0,825018⟩
                (.cut 21 ⟨607146,246733,0,830603⟩ (.cut 21 ⟨591134,246733,0,838609⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf) .leaf .leaf (.cut 18 ⟨633795,264191,0,787001⟩ .leaf .leaf .leaf .leaf))))
             (.edge 106
              (.cut 10 ⟨623407,258773,0,854615⟩ (.cut 21 ⟨587508,246733,0,840422⟩ .leaf .leaf .leaf .leaf) .leaf .leaf (.cut 52 ⟨633128,826097,0,825018⟩ .leaf .leaf .leaf .leaf))
              (.cut 10 ⟨623407,258773,0,854615⟩
               (.cut 21 ⟨587508,246733,0,840422⟩
                (.cut 34 ⟨575838,231110,0,864652⟩
                 (.cut 34 ⟨568058,231110,0,868542⟩ (.cut 41 ⟨553791,219435,0,869745⟩ .leaf .leaf .leaf .leaf) .leaf .leaf (.cut 47 ⟨572789,230076,0,865495⟩ .leaf .leaf .leaf .leaf)) .leaf .leaf
                 (.cut 20 ⟨582157,854762,0,828067⟩
                  (.cut 20 ⟨579481,857438,0,828067⟩ (.cut 48 ⟨0,843710,543159,0⟩ .leaf .leaf .leaf .leaf) (.cut 50 ⟨577079,231408,0,857022⟩ .leaf .leaf .leaf .leaf) .leaf .leaf)
                  (.cut 21 ⟨582681,246733,0,842836⟩ (.cut 50 ⟨577079,231408,0,857022⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf) .leaf .leaf)) .leaf .leaf (.cut 25 ⟨602649,250344,0,812938⟩ .leaf .leaf .leaf .leaf)) .leaf .leaf
               (.cut 52 ⟨631163,828062,0,825018⟩
                (.cut 21 ⟨607148,246733,0,830602⟩
                 (.cut 21 ⟨591138,246733,0,838607⟩ (.cut 21 ⟨582681,246733,0,842836⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf) .leaf .leaf .leaf) .leaf .leaf (.cut 18 ⟨633795,264191,0,787001⟩ .leaf .leaf .leaf .leaf))))))
           (.edge 35
            (.cut 7 ⟨611650,251796,0,873912⟩
             (.cut 7 ⟨589342,251796,0,885066⟩
              (.cut 31 ⟨570355,240653,0,888388⟩ (.cut 36 ⟨553897,230477,0,890917⟩ .leaf .leaf .leaf .leaf) .leaf .leaf
               (.cut 36 ⟨579213,230477,0,878259⟩ (.cut 34 ⟨565395,231110,0,869874⟩ .leaf .leaf .leaf .leaf) .leaf .leaf
                (.cut 20 ⟨581824,855095,0,828067⟩ (.cut 34 ⟨570756,231110,0,867193⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf))) .leaf .leaf
              (.cut 21 ⟨582681,246733,0,842836⟩ (.cut 34 ⟨566790,231110,0,869176⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf)) .leaf .leaf
             (.cut 10 ⟨625013,258773,0,853812⟩
              (.cut 21 ⟨590184,246733,0,839084⟩ (.cut 34 ⟨579228,231110,0,862957⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf) .leaf .leaf (.cut 20 ⟨589927,846992,0,828067⟩ .leaf .leaf .leaf .leaf)))
            (.cut 7 ⟨611650,251796,0,873912⟩
             (.cut 7 ⟨589342,251796,0,885066⟩
              (.cut 31 ⟨570355,240653,0,888388⟩
               (.cut 36 ⟨553897,230477,0,890917⟩ (.cut 32 ⟨516395,204617,0,881076⟩ .leaf .leaf .leaf .leaf) .leaf .leaf (.cut 35 ⟨560631,865390,0,791965⟩ .leaf .leaf .leaf .leaf)) .leaf .leaf
               (.cut 20 ⟨575574,861345,0,828067⟩ (.cut 35 ⟨563241,862780,0,791965⟩ .leaf .leaf .leaf .leaf)
                (.cut 36 ⟨579213,230477,0,878259⟩ .leaf .leaf .leaf (.cut 20 ⟨582458,854461,0,828067⟩ .leaf .leaf .leaf .leaf)) .leaf .leaf)) .leaf .leaf
              (.cut 21 ⟨582681,246733,0,842836⟩ (.cut 34 ⟨566790,231110,0,869176⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf)) .leaf .leaf
             (.cut 10 ⟨625013,258773,0,853812⟩
              (.cut 21 ⟨590184,246733,0,839084⟩
               (.cut 20 ⟨575995,860924,0,828067⟩ .leaf (.cut 34 ⟨579228,231110,0,862957⟩ .leaf .leaf .leaf .leaf) .leaf .leaf) .leaf .leaf .leaf) .leaf .leaf
              (.cut 20 ⟨589927,848576,0,827275⟩ .leaf .leaf .leaf (.cut 35 ⟨564207,861814,0,791965⟩ .leaf .leaf .leaf .leaf))))))
          (.edge 10
           (.edge 33
            (.cut 18 ⟨633795,264191,0,787001⟩
             (.cut 25 ⟨602649,250344,0,812938⟩
              (.cut 21 ⟨582681,246733,0,842836⟩
               (.cut 34 ⟨565395,231110,0,869874⟩
                (.cut 45 ⟨559943,228065,0,886137⟩ (.cut 32 ⟨516395,204617,0,881076⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf) .leaf .leaf (.cut 47 ⟨576463,230076,0,863658⟩ .leaf .leaf .leaf .leaf)) .leaf .leaf .leaf) .leaf .leaf .leaf) .leaf .leaf .leaf)
            (.edge 107
             (.edge 162
              (.cut 18 ⟨633795,264191,0,787001⟩
               (.cut 25 ⟨602649,250344,0,812938⟩
                (.cut 21 ⟨582681,246733,0,842836⟩
                 (.cut 34 ⟨570950,231110,0,867096⟩ (.cut 34 ⟨565395,231110,0,869874⟩ .leaf .leaf .leaf .leaf) .leaf .leaf (.cut 42 ⟨578670,230881,0,863085⟩ .leaf .leaf .leaf .leaf)) .leaf .leaf .leaf) .leaf .leaf .leaf) .leaf .leaf .leaf)
              (.cut 18 ⟨633795,264191,0,787001⟩
               (.cut 25 ⟨602649,250344,0,812938⟩
                (.cut 21 ⟨582681,246733,0,842836⟩
                 (.cut 34 ⟨572614,231110,0,866264⟩ (.cut 34 ⟨565902,231110,0,869620⟩ .leaf .leaf .leaf .leaf) .leaf .leaf (.cut 47 ⟨578871,230076,0,862454⟩ .leaf .leaf .leaf .leaf)) .leaf .leaf .leaf) .leaf .leaf .leaf) .leaf .leaf .leaf))
             (.edge 106
              (.cut 18 ⟨633795,264191,0,787001⟩
               (.cut 25 ⟨602649,250344,0,812938⟩ (.cut 21 ⟨582681,246733,0,842836⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf) .leaf .leaf .leaf)
              (.cut 18 ⟨633795,264191,0,787001⟩
               (.cut 25 ⟨602649,250344,0,812938⟩
                (.cut 21 ⟨582681,246733,0,842836⟩
                 (.cut 34 ⟨572620,231110,0,866261⟩
                  (.cut 34 ⟨565912,231110,0,869615⟩ (.cut 41 ⟨553791,219435,0,869745⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf) .leaf .leaf
                  (.cut 47 ⟨578873,230076,0,862453⟩ (.cut 51 ⟨576178,229722,0,863566⟩ .leaf .leaf .leaf .leaf) .leaf .leaf (.cut 50 ⟨577193,231408,0,856965⟩ .leaf .leaf .leaf .leaf))) .leaf .leaf .leaf) .leaf .leaf .leaf) .leaf .leaf .leaf))))
           (.edge 35
            (.cut 18 ⟨633795,264191,0,787001⟩
             (.cut 25 ⟨602649,250344,0,812938⟩
              (.cut 21 ⟨582681,246733,0,842836⟩ (.cut 34 ⟨565395,231110,0,869874⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf) .leaf .leaf .leaf) .leaf .leaf .leaf)
            (.cut 18 ⟨633795,264191,0,787001⟩
             (.cut 25 ⟨602649,250344,0,812938⟩
              (.cut 20 ⟨582227,854692,0,828067⟩ (.cut 34 ⟨565395,231110,0,869874⟩ .leaf .leaf .leaf .leaf) (.cut 21 ⟨582681,246733,0,842836⟩ .leaf .leaf .leaf .leaf) .leaf .leaf) .leaf .leaf .leaf) .leaf .leaf .leaf))))
         (.edge 37
          (.edge 12
           (.cut 7 ⟨609984,251796,0,874745⟩
            (.cut 20 ⟨567457,869462,0,828067⟩
             (.cut 35 ⟨540745,885276,0,791965⟩
              (.cut 32 ⟨515097,204617,0,881725⟩ (.combine 2 2 [(211,38),(169,32)]) .leaf .leaf (.cut 60 ⟨529154,900397,0,870134⟩ .leaf .leaf .leaf .leaf))
              (.cut 36 ⟨551965,230477,0,891883⟩ (.cut 32 ⟨516395,204617,0,881076⟩ .leaf .leaf .leaf .leaf) .leaf .leaf
               (.cut 60 ⟨553585,871405,0,874695⟩ (.cut 32 ⟨516395,204617,0,881076⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf)) .leaf .leaf)
             (.cut 37 ⟨583711,239810,0,881102⟩
              (.cut 40 ⟨561995,228816,0,885658⟩ (.cut 32 ⟨516395,204617,0,881076⟩ .leaf .leaf .leaf .leaf) .leaf .leaf (.cut 34 ⟨567082,231110,0,869030⟩ .leaf .leaf .leaf .leaf)) .leaf .leaf (.cut 21 ⟨582681,246733,0,842836⟩ .leaf .leaf .leaf .leaf)) .leaf .leaf) .leaf .leaf
            (.cut 20 ⟨589852,859229,0,821986⟩
             (.cut 20 ⟨557391,879528,0,828067⟩ (.cut 35 ⟨535712,890309,0,791965⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf)
             (.cut 10 ⟨622791,258773,0,854923⟩ (.cut 21 ⟨588148,246733,0,840102⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf) .leaf .leaf))
           (.cut 7 ⟨611650,251796,0,873912⟩
            (.cut 20 ⟨578147,858772,0,828067⟩
             (.cut 35 ⟨555947,870074,0,791965⟩
              (.cut 32 ⟨516395,204617,0,881076⟩ .leaf .leaf .leaf (.combine 2 1 [(42,38),(148,60)])) (.cut 40 ⟨558285,228816,0,887513⟩ .leaf .leaf .leaf .leaf) .leaf .leaf)
             (.cut 37 ⟨584823,239810,0,880546⟩ (.cut 31 ⟨567343,240653,0,889894⟩ .leaf .leaf .leaf .leaf) .leaf .leaf (.cut 21 ⟨582681,246733,0,842836⟩ .leaf .leaf .leaf .leaf)) .leaf .leaf) .leaf .leaf (.cut 20 ⟨589927,846992,0,828067⟩ .leaf .leaf .leaf .leaf)))
          (.edge 34
           (.cut 7 ⟨611650,251796,0,873912⟩
            (.cut 20 ⟨581267,855652,0,828067⟩ (.cut 32 ⟨516395,204617,0,881076⟩ .leaf .leaf .leaf .leaf)
             (.cut 37 ⟨584823,239810,0,880546⟩ (.cut 31 ⟨567343,240653,0,889894⟩ .leaf .leaf .leaf .leaf) .leaf .leaf (.cut 21 ⟨582681,246733,0,842836⟩ .leaf .leaf .leaf .leaf)) .leaf .leaf) .leaf .leaf (.cut 20 ⟨589927,846992,0,828067⟩ .leaf .leaf .leaf .leaf))
           (.cut 20 ⟨589927,846992,0,828067⟩
            (.cut 20 ⟨570405,866514,0,828067⟩
             (.cut 35 ⟨555195,870826,0,791965⟩
              (.cut 41 ⟨544253,219435,0,874514⟩ (.cut 32 ⟨516395,204617,0,881076⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf) .leaf .leaf .leaf)
             (.cut 36 ⟨577469,230477,0,879131⟩ (.cut 34 ⟨565395,231110,0,869874⟩ .leaf .leaf .leaf .leaf) .leaf .leaf (.cut 20 ⟨580166,856753,0,828067⟩ .leaf .leaf .leaf .leaf)) .leaf .leaf)
            (.cut 18 ⟨633795,264191,0,787001⟩ (.cut 25 ⟨602649,250344,0,812938⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf) .leaf (.cut 18 ⟨633795,264191,0,787001⟩ .leaf .leaf .leaf .leaf)))))
        (.edge 63
         (.edge 34
          (.edge 33
           (.cut 7 ⟨611650,251796,0,873912⟩
            (.cut 7 ⟨589342,251796,0,885066⟩ (.cut 31 ⟨570355,240653,0,888388⟩ .leaf .leaf .leaf .leaf) .leaf .leaf (.cut 21 ⟨582681,246733,0,842836⟩ .leaf .leaf .leaf .leaf)) .leaf .leaf (.cut 10 ⟨625013,258773,0,853812⟩ .leaf .leaf .leaf .leaf))
           (.edge 107
            (.edge 162
             (.cut 10 ⟨621737,258773,0,855450⟩ (.cut 21 ⟨584724,246733,0,841814⟩ .leaf .leaf .leaf .leaf) .leaf .leaf (.cut 52 ⟨631163,828062,0,825018⟩ .leaf .leaf .leaf .leaf))
             (.cut 10 ⟨623399,258773,0,854619⟩ (.cut 21 ⟨587496,246733,0,840428⟩ .leaf .leaf .leaf .leaf) .leaf .leaf (.cut 52 ⟨631163,828062,0,825018⟩ .leaf .leaf .leaf .leaf)))
            (.edge 106
             (.cut 10 ⟨623407,258773,0,854615⟩ (.cut 21 ⟨587508,246733,0,840422⟩ .leaf .leaf .leaf .leaf) .leaf .leaf (.cut 52 ⟨633128,826097,0,825018⟩ .leaf .leaf .leaf .leaf))
             (.cut 10 ⟨623407,258773,0,854615⟩ (.cut 21 ⟨587508,246733,0,840422⟩ .leaf .leaf .leaf .leaf) .leaf .leaf (.cut 52 ⟨631163,828062,0,825018⟩ .leaf .leaf .leaf .leaf)))))
          (.edge 33
           (.edge 86
            (.edge 101
             (.cut 18 ⟨633795,264191,0,787001⟩
              (.cut 25 ⟨602649,250344,0,812938⟩
               (.cut 21 ⟨582681,246733,0,842836⟩ (.cut 34 ⟨565395,231110,0,869874⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf) .leaf .leaf .leaf) .leaf .leaf .leaf)
             (.cut 18 ⟨633795,264191,0,787001⟩
              (.cut 25 ⟨602649,250344,0,812938⟩ (.cut 21 ⟨582681,246733,0,842836⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf) .leaf .leaf .leaf))
            (.edge 84
             (.cut 18 ⟨633795,264191,0,787001⟩ (.cut 25 ⟨602649,250344,0,812938⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf)
             (.cut 7 ⟨635462,251796,0,862006⟩ (.cut 25 ⟨602649,250344,0,812938⟩ .leaf .leaf .leaf .leaf) .leaf .leaf (.cut 52 ⟨651320,807905,0,825018⟩ .leaf .leaf .leaf .leaf))))
           (.edge 86
            (.edge 101
             (.edge 107
              (.edge 162
               (.cut 18 ⟨633795,264191,0,787001⟩
                (.cut 25 ⟨602649,250344,0,812938⟩ (.cut 21 ⟨582681,246733,0,842836⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf) .leaf .leaf .leaf)
               (.cut 18 ⟨633795,264191,0,787001⟩
                (.cut 25 ⟨602649,250344,0,812938⟩ (.cut 21 ⟨582681,246733,0,842836⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf) .leaf .leaf .leaf))
              (.edge 106
               (.cut 18 ⟨633795,264191,0,787001⟩
                (.cut 25 ⟨602649,250344,0,812938⟩ (.cut 21 ⟨582681,246733,0,842836⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf) .leaf .leaf .leaf)
               (.cut 18 ⟨633795,264191,0,787001⟩
                (.cut 25 ⟨602649,250344,0,812938⟩ (.cut 21 ⟨582681,246733,0,842836⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf) .leaf .leaf .leaf)))
             (.edge 107
              (.edge 162
               (.cut 18 ⟨633795,264191,0,787001⟩
                (.cut 25 ⟨602649,250344,0,812938⟩ (.cut 21 ⟨582681,246733,0,842836⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf) .leaf .leaf .leaf)
               (.cut 18 ⟨633795,264191,0,787001⟩
                (.cut 25 ⟨602649,250344,0,812938⟩ (.cut 21 ⟨582681,246733,0,842836⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf) .leaf .leaf .leaf))
              (.edge 106
               (.cut 18 ⟨633795,264191,0,787001⟩
                (.cut 25 ⟨602649,250344,0,812938⟩ (.cut 21 ⟨582681,246733,0,842836⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf) .leaf .leaf .leaf)
               (.cut 18 ⟨633795,264191,0,787001⟩
                (.cut 25 ⟨602649,250344,0,812938⟩ (.cut 21 ⟨582681,246733,0,842836⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf) .leaf .leaf .leaf))))
            (.edge 107
             (.edge 162
              (.edge 84 (.cut 18 ⟨633795,264191,0,787001⟩ .leaf .leaf .leaf .leaf) (.cut 52 ⟨651320,807905,0,825018⟩ .leaf .leaf .leaf .leaf))
              (.edge 84 (.cut 18 ⟨633795,264191,0,787001⟩ .leaf .leaf .leaf .leaf) (.cut 52 ⟨651320,807905,0,825018⟩ .leaf .leaf .leaf .leaf)))
             (.edge 84
              (.cut 18 ⟨633795,264191,0,787001⟩
               (.cut 25 ⟨602649,250344,0,812938⟩ (.cut 21 ⟨582681,246733,0,842836⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf) .leaf .leaf .leaf)
              (.cut 52 ⟨651320,807905,0,825018⟩ (.cut 10 ⟨627545,258773,0,852546⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf)))))) .leaf))))))
   (.edge 230
    (.edge 14 (.edge 160 (.edge 36 .leaf .leaf) (.edge 8 .leaf (.edge 97 .leaf .leaf))) (.edge 310 .leaf (.edge 57 .leaf (.edge 56 .leaf .leaf)))) (.edge 48 (.edge 310 .leaf .leaf) (.edge 2 .leaf (.edge 1 .leaf .leaf)))))

private theorem checked2031 :
    Branch.checkWith profiles rows2031 ⟨2,0,3,1⟩ edgesUsed aux2031 tree2031 = true := by
  decide +kernel

def remaining4 : List Quad := [
  ⟨0,1,3,2⟩, ⟨0,2,3,1⟩, ⟨0,3,1,2⟩, ⟨3,0,2,1⟩]

theorem remaining4_length : remaining4.length = 4 := by decide +kernel

theorem remaining4_nodup : remaining4.Nodup := by decide +kernel

theorem remaining4_subset {q : Quad} (hq : q ∈ remaining4) : q ∈ remaining5 := by
  have h : ∀ p ∈ remaining4, p ∈ remaining5 := by decide +kernel
  exact h q hq

theorem mem_remaining4 {n j : ℕ} (hij : 9 < j) (hj : j ≤ n/2) {pos : ℕ → ℕ}
    (ht : ∀ p, pos p < 9) (hd : ∀ p, top n 9 p ∣ n-pos p)
    (hbad : ¬∃ q : ℕ, q.Prime ∧ 9 ≤ q ∧ q ∣ Nat.gcd (n.choose 9) (n.choose j))
    (hr : NineRestrictions n) : Quad.pack pos ∈ remaining4 := by
  have hn14 : 14 ≤ n := by omega
  have hn9 : 9 ≤ n := le_trans (by decide) hn14
  have hfs : ∀ f ∈ profiles, f.bound n pos :=
    List.forall_mem_cons.mpr ⟨P54.bound hij hj ht hd hbad,
      List.forall_mem_cons.mpr ⟨P99.bound hij hj ht hd hbad,
        List.forall_mem_cons.mpr ⟨P164.bound hij hj ht hd hbad, by simp⟩⟩⟩
  have he : Holds n edgesUsed :=
    holds_append (PairBounds.verified hr.1 hn14) <|
        holds_append (MoreEdges.verified hr.1 hn14) (Multi.baseEdges_hold hr.1 hn14)
  have hc : ∀ p ∈ remaining5,
      p ≠ ⟨2,0,3,1⟩ →
      p ∈ remaining4 := by decide +kernel
  have ha : Combine.RowsHold (levels n) aux2031 :=
    Combine.RowsHold.cons (Gain.cut0_holds hr.1 hn9) <|
    Combine.RowsHold.cons (Gain.cut2_holds hr.1 hn9) <|
    Combine.RowsHold.cons (Gain.cut3_holds hr.1 hn9) <|
    Combine.RowsHold.cons (Gain.cut4_holds hr.1 hn9) <|
    Combine.RowsHold.cons (Gain.cut5_holds hr.1 hn9) <|
    Combine.RowsHold.cons (Gain.cut6_holds hr.1 hn9) <|
    Combine.RowsHold.cons (Gain.cut7_holds hr.1 hn9) <|
    Combine.RowsHold.cons (Gain.cut8_holds hr.1 hn9) <|
    Combine.RowsHold.cons (Gain.cut9_holds hr.1 hn9) <|
    Combine.RowsHold.nil _
  exact hc _ (mem_remaining5 hij hj ht hd hbad hr)
    (Branch.excludeWith hn14 ht hd hr hfs valid2031 he ha checked2031)

end Erdos699.Peaks.Nine.Portfolio
