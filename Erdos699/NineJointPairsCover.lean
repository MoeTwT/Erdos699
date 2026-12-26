module

public import Erdos699.NinePeakPairsCover
public import Erdos699.NineTwoThree
public import Erdos699.NineJointPairs1
public import Erdos699.NineJointPairs2
public import Erdos699.NineJointPairs3

/-!
# Excluding (1,0,2,3) and (1,2,0,3)
-/

@[expose] public section
namespace Erdos699.Peaks.Nine.Portfolio
open Slots Fourteen

set_option exponentiation.threshold 1000000000
set_option maxRecDepth 16000
set_option maxHeartbeats 12000000

private def profiles : List Multi.Profile :=
  [⟨P54.m,181,5187⟩, ⟨P99.m,289,9089⟩, ⟨P164.m,462,17878⟩]

private def edgesUsed := PairBounds.edges ++ (MoreEdges.edges ++ Multi.baseEdges)

private def extraEdges := TwoThree.edges ++ edgesUsed

private def aux1023 : List Combine.Row := [Gain.cut0, Gain.cut1, Gain.cut2, Gain.cut3, Gain.cut4, Gain.cut5, Gain.cut6, Gain.cut7, Gain.cut9]

private def rows1023 : List Joint := [Nine.Rows.p9, Nine.Rows.s4, Nine.Rows.s8, Nine.Rows.v10, Nine.Rows.v31, Nine.Rows.z1, Nine.Rows.z2, Nine.Rows.z3, Nine.Rows.z4, Nine.Rows.z5, Nine.Rows.z6, Nine.Rows.z7, Nine.Rows.z8, Nine.Rows.z9, Nine.Rows.z10, Nine.Rows.z11, Nine.Rows.z12, Nine.Rows.z13, Nine.Rows.z14, Nine.Rows.z15, Nine.Rows.z16, Nine.Rows.z17, Nine.Rows.z18, Nine.Rows.z19, Nine.Rows.z20, Nine.Rows.z21, Nine.Rows.z22, Nine.Rows.z23, Nine.Rows.z24, Nine.Rows.z25, Nine.Rows.z26, Nine.Rows.z27, Nine.Rows.z28, Nine.Rows.z29, Nine.Rows.z30, Nine.Rows.z31, Nine.Rows.z32, Nine.Rows.z33, Nine.Rows.z34, Nine.Rows.z35, Nine.Rows.z36, Nine.Rows.z37, Nine.Rows.z38]

private theorem valid1023 : Multi.Verified rows1023 :=
  List.forall_mem_cons.mpr ⟨⟨Nine.Rows.p9_numeric, Nine.Rows.p9_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.s4_numeric, Nine.Rows.s4_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.s8_numeric, Nine.Rows.s8_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v10_numeric, Nine.Rows.v10_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v31_numeric, Nine.Rows.v31_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.z1_numeric, Nine.Rows.z1_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.z2_numeric, Nine.Rows.z2_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.z3_numeric, Nine.Rows.z3_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.z4_numeric, Nine.Rows.z4_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.z5_numeric, Nine.Rows.z5_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.z6_numeric, Nine.Rows.z6_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.z7_numeric, Nine.Rows.z7_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.z8_numeric, Nine.Rows.z8_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.z9_numeric, Nine.Rows.z9_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.z10_numeric, Nine.Rows.z10_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.z11_numeric, Nine.Rows.z11_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.z12_numeric, Nine.Rows.z12_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.z13_numeric, Nine.Rows.z13_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.z14_numeric, Nine.Rows.z14_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.z15_numeric, Nine.Rows.z15_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.z16_numeric, Nine.Rows.z16_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.z17_numeric, Nine.Rows.z17_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.z18_numeric, Nine.Rows.z18_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.z19_numeric, Nine.Rows.z19_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.z20_numeric, Nine.Rows.z20_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.z21_numeric, Nine.Rows.z21_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.z22_numeric, Nine.Rows.z22_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.z23_numeric, Nine.Rows.z23_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.z24_numeric, Nine.Rows.z24_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.z25_numeric, Nine.Rows.z25_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.z26_numeric, Nine.Rows.z26_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.z27_numeric, Nine.Rows.z27_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.z28_numeric, Nine.Rows.z28_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.z29_numeric, Nine.Rows.z29_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.z30_numeric, Nine.Rows.z30_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.z31_numeric, Nine.Rows.z31_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.z32_numeric, Nine.Rows.z32_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.z33_numeric, Nine.Rows.z33_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.z34_numeric, Nine.Rows.z34_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.z35_numeric, Nine.Rows.z35_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.z36_numeric, Nine.Rows.z36_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.z37_numeric, Nine.Rows.z37_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.z38_numeric, Nine.Rows.z38_common⟩,
    by simp⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def tree1023 : Branch.Tree :=
  (.edge 105
   (.edge 30
    (.edge 16 (.edge 162 .leaf (.edge 10 .leaf .leaf)) (.edge 104 (.edge 266 .leaf .leaf) (.edge 59 .leaf .leaf)))
    (.edge 310
     (.edge 40
      (.edge 38 (.edge 83 .leaf .leaf) (.edge 65 (.edge 164 .leaf (.edge 33 .leaf .leaf)) .leaf))
      (.edge 10
       (.edge 96 (.edge 65 (.edge 7 (.edge 162 .leaf .leaf) .leaf) .leaf)
        (.edge 65
         (.edge 7
          (.edge 42
           (.edge 44 (.edge 45 .leaf .leaf)
            (.edge 18 (.edge 234 .leaf (.combine 2 1 [(126,18),(22,19),(168,20)])) (.edge 234 .leaf (.combine 2 1 [(126,18),(21,21),(169,20)]))))
           (.edge 54
            (.edge 17 (.edge 234 .leaf (.combine 2 1 [(126,18),(21,22),(169,20)])) (.edge 234 .leaf (.combine 2 1 [(126,18),(21,23),(169,20)])))
            (.edge 234 .leaf
             (.cut 18 ⟨0,0,594769,808631⟩ .leaf .leaf .leaf (.cut 31 ⟨0,0,595314,790240⟩ .leaf .leaf .leaf .leaf))))) .leaf) .leaf))
       (.edge 110 (.edge 65 (.edge 77 .leaf (.edge 78 .leaf .leaf)) .leaf) (.edge 13 .leaf .leaf))))
     (.edge 113
      (.edge 83
       (.edge 102 .leaf
        (.edge 6 (.edge 38 .leaf .leaf)
         (.edge 38 .leaf
          (.cut 48 ⟨594234,868205,0,866148⟩ .leaf .leaf .leaf
           (.cut 48 ⟨604477,880009,0,844101⟩ .leaf .leaf .leaf (.cut 46 ⟨631163,828062,0,825018⟩ .leaf .leaf .leaf .leaf))))))
       (.edge 75
        (.edge 6
         (.edge 36 (.edge 12 (.edge 38 .leaf (.edge 35 .leaf (.edge 109 .leaf .leaf))) .leaf)
          (.edge 12 (.edge 35 .leaf (.edge 109 .leaf .leaf)) (.edge 37 .leaf (.cut 48 ⟨604477,853817,0,870293⟩ .leaf .leaf .leaf .leaf))))
         (.edge 39
          (.edge 38 .leaf
           (.edge 14
            (.cut 48 ⟨598568,866038,0,863981⟩ .leaf .leaf .leaf
             (.cut 48 ⟨604477,880009,0,844101⟩ .leaf .leaf .leaf (.cut 46 ⟨631163,828062,0,825018⟩ .leaf .leaf .leaf .leaf))) .leaf)) (.edge 36 .leaf (.cut 48 ⟨604477,859278,0,864832⟩ .leaf .leaf .leaf .leaf)))) (.edge 65 (.edge 36 (.edge 38 .leaf .leaf) .leaf) .leaf)))
      (.edge 9
       (.edge 114
        (.edge 6 .leaf
         (.cut 48 ⟨586909,880009,0,861669⟩ .leaf .leaf .leaf
          (.cut 52 ⟨564759,909455,0,845044⟩ .leaf .leaf .leaf
           (.cut 51 ⟨566465,918907,0,837871⟩ .leaf
            (.cut 53 ⟨563909,913614,0,839751⟩ .leaf (.cut 47 ⟨624036,908055,0,839485⟩ .leaf .leaf .leaf .leaf) .leaf (.cut 37 ⟨0,914704,509737,0⟩ .leaf .leaf (.combine 2 1 [(148,41),(42,51)]) .leaf)) .leaf (.cut 37 ⟨0,918291,506150,0⟩ .leaf .leaf (.combine 2 1 [(148,39),(42,50)]) .leaf))))) (.edge 74 (.combine 2 1 [(21,8),(43,9),(126,49)]) .leaf))
       (.edge 75
        (.edge 6
         (.edge 36 (.edge 12 (.edge 35 .leaf (.edge 109 .leaf .leaf)) .leaf)
          (.edge 12 (.edge 35 .leaf (.edge 109 .leaf .leaf)) (.edge 37 .leaf (.cut 48 ⟨604477,853817,0,870293⟩ .leaf .leaf .leaf .leaf))))
         (.edge 39
          (.edge 14
           (.cut 48 ⟨598150,867526,0,862911⟩ .leaf .leaf .leaf
            (.cut 54 ⟨556379,896191,0,847115⟩ .leaf .leaf .leaf (.cut 46 ⟨631163,828062,0,825018⟩ .leaf .leaf .leaf .leaf))) .leaf) (.edge 36 .leaf (.cut 48 ⟨604477,859278,0,864832⟩ .leaf .leaf .leaf .leaf)))) (.edge 65 (.edge 36 .leaf .leaf) .leaf))))))
   (.edge 232
    (.edge 16 (.edge 162 .leaf (.edge 10 .leaf (.edge 99 .leaf (.edge 31 .leaf .leaf))))
     (.edge 312 (.edge 61 .leaf .leaf) (.edge 59 .leaf (.edge 58 .leaf (.edge 239 (.edge 11 .leaf .leaf) .leaf)))))
    (.edge 50 (.edge 312 (.edge 61 .leaf .leaf) (.edge 59 .leaf .leaf))
     (.edge 4
      (.edge 24
       (.edge 32
        (.edge 128 .leaf
         (.edge 11
          (.edge 292 (.edge 57 .leaf (.combine 2 2 [(127,11),(169,12)])) (.edge 20 (.combine 2 2 [(127,11),(169,13)]) .leaf))
          (.edge 30
           (.edge 20 (.edge 31 (.combine 2 2 [(127,17),(169,13)]) (.combine 2 2 [(127,11),(169,13)])) (.combine 2 2 [(169,14)]))
           (.edge 20 (.edge 1 (.combine 2 2 [(169,10)]) (.combine 2 2 [(169,13)])) (.edge 1 (.combine 2 2 [(169,10)]) (.combine 2 2 [(169,14)]))))))
        (.edge 128 .leaf
         (.edge 28
          (.edge 1 (.combine 2 2 [(169,10)])
           (.cut 14 ⟨800387,636930,693339,0⟩ .leaf .leaf (.cut 14 ⟨803717,636930,686680,0⟩ .leaf .leaf .leaf .leaf) .leaf))
          (.edge 0
           (.edge 1 .leaf
            (.edge 22
             (.cut 14 ⟨803717,636930,686680,0⟩ .leaf .leaf
              (.cut 30 ⟨824408,710649,0,0⟩
               (.cut 34 ⟨822374,711821,0,0⟩ (.combine 2 1 [(169,36)]) (.cut 35 ⟨822495,710461,0,0⟩ .leaf .leaf .leaf .leaf) .leaf .leaf)
               (.cut 15 ⟨825829,575434,684896,0⟩
                (.cut 33 ⟨824652,709702,0,0⟩
                 (.cut 34 ⟨824099,710096,0,0⟩ .leaf
                  (.cut 34 ⟨824375,709820,0,0⟩ .leaf (.cut 42 ⟨824572,709741,0,0⟩ .leaf .leaf .leaf .leaf) .leaf .leaf) .leaf .leaf)
                 (.cut 40 ⟨825093,574707,685943,0⟩
                  (.cut 43 ⟨824829,574612,686416,0⟩ (.cut 44 ⟨824705,574429,686555,0⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf) .leaf .leaf .leaf) .leaf .leaf) .leaf (.cut 30 ⟨825737,709320,0,0⟩ .leaf .leaf .leaf .leaf) .leaf) .leaf .leaf) .leaf)
             (.cut 14 ⟨803717,636930,686680,0⟩ .leaf .leaf
              (.cut 30 ⟨824654,710403,0,0⟩
               (.cut 34 ⟨822497,711698,0,0⟩ (.combine 2 1 [(169,35)])
                (.cut 35 ⟨822495,710461,0,0⟩ .leaf
                 (.cut 34 ⟨824194,710001,0,0⟩ .leaf
                  (.cut 34 ⟨824406,709789,0,0⟩ .leaf (.cut 3 ⟨750184,0,0,683747⟩ .leaf .leaf .leaf .leaf) .leaf .leaf) .leaf .leaf) .leaf .leaf) .leaf .leaf)
               (.cut 15 ⟨825993,575434,684568,0⟩
                (.cut 38 ⟨825229,575125,685915,0⟩
                 (.cut 33 ⟨824590,709764,0,0⟩
                  (.cut 34 ⟨824191,710004,0,0⟩ .leaf (.cut 34 ⟨824390,709805,0,0⟩ .leaf .leaf .leaf .leaf) .leaf .leaf)
                  (.cut 43 ⟨824874,574612,686326,0⟩
                  (.cut 44 ⟨824720,574429,686525,0⟩ (.cut 3 ⟨750184,0,0,683747⟩ .leaf .leaf .leaf .leaf) .leaf (.cut 44 ⟨824771,574429,686423,0⟩ .leaf .leaf .leaf .leaf) .leaf) .leaf .leaf .leaf) .leaf .leaf) .leaf (.cut 33 ⟨824652,709702,0,0⟩ .leaf .leaf .leaf .leaf) .leaf) .leaf .leaf .leaf) .leaf .leaf) .leaf)))
           (.edge 22 (.combine 2 2 [(169,15)]) (.cut 15 ⟨823903,575434,688748,0⟩ .leaf .leaf .leaf .leaf))))))
       (.edge 19
        (.edge 128 .leaf
         (.edge 0
          (.edge 1 .leaf
           (.cut 14 ⟨803717,636930,686680,0⟩ .leaf .leaf
            (.cut 30 ⟨824654,710403,0,0⟩
             (.cut 34 ⟨822497,711698,0,0⟩ (.combine 2 1 [(169,35)])
              (.cut 35 ⟨822495,710461,0,0⟩ .leaf
               (.cut 34 ⟨824194,710001,0,0⟩ .leaf
                (.cut 34 ⟨824406,709789,0,0⟩ .leaf (.cut 3 ⟨750184,0,0,683747⟩ .leaf .leaf .leaf .leaf) .leaf .leaf) .leaf .leaf) .leaf .leaf) .leaf .leaf)
             (.cut 15 ⟨825993,575434,684568,0⟩
              (.cut 38 ⟨825229,575125,685915,0⟩
               (.cut 33 ⟨824590,709764,0,0⟩
                (.cut 34 ⟨824191,710004,0,0⟩ .leaf (.cut 34 ⟨824390,709805,0,0⟩ .leaf .leaf .leaf .leaf) .leaf .leaf)
                (.cut 43 ⟨824874,574612,686326,0⟩
                 (.cut 44 ⟨824720,574429,686525,0⟩ (.cut 3 ⟨750184,0,0,683747⟩ .leaf .leaf .leaf .leaf) .leaf (.cut 44 ⟨824771,574429,686423,0⟩ .leaf .leaf .leaf .leaf) .leaf) .leaf .leaf .leaf) .leaf .leaf) .leaf (.cut 33 ⟨824652,709702,0,0⟩ .leaf .leaf .leaf .leaf) .leaf) .leaf .leaf .leaf) .leaf .leaf) .leaf))
          (.edge 29
           (.edge 185
            (.cut 16 ⟨833328,574237,686712,0⟩ .leaf .leaf (.cut 16 ⟨836085,574237,681199,0⟩ .leaf .leaf (.combine 2 1 [(169,32)]) .leaf) .leaf)
            (.edge 295
             (.cut 16 ⟨834328,574237,684712,0⟩ .leaf .leaf (.cut 29 ⟨841587,694775,0,0⟩ .leaf .leaf .leaf .leaf) .leaf)
             (.edge 172
              (.cut 16 ⟨834328,574237,684712,0⟩ .leaf .leaf (.cut 29 ⟨841587,694775,0,0⟩ .leaf .leaf .leaf .leaf) .leaf)
              (.cut 16 ⟨834677,574237,684014,0⟩ .leaf .leaf (.cut 29 ⟨841848,694514,0,0⟩ .leaf .leaf .leaf .leaf) .leaf))))
           (.edge 295
            (.edge 185 (.cut 16 ⟨833328,574237,686712,0⟩ .leaf .leaf .leaf .leaf) (.cut 16 ⟨834328,574237,684712,0⟩ .leaf .leaf .leaf .leaf))
            (.edge 205
             (.edge 172 (.cut 16 ⟨834328,574237,684712,0⟩ .leaf .leaf .leaf .leaf) (.cut 16 ⟨835170,574237,683028,0⟩ .leaf .leaf .leaf .leaf))
             (.edge 129 (.cut 16 ⟨835742,574237,681884,0⟩ .leaf .leaf .leaf .leaf) (.cut 16 ⟨836085,574237,681199,0⟩ .leaf .leaf (.combine 2 1 [(169,29)]) .leaf)))))))
        (.edge 129
         (.edge 128 .leaf
          (.edge 295
           (.edge 185 (.combine 2 2 [(169,16)]) (.cut 16 ⟨834328,574237,684712,0⟩ .leaf .leaf .leaf .leaf))
           (.edge 205
            (.edge 172 (.combine 2 2 [(169,16)]) (.cut 16 ⟨835170,574237,683028,0⟩ .leaf .leaf .leaf .leaf)) (.cut 16 ⟨835742,574237,681884,0⟩ .leaf .leaf .leaf .leaf))))
         (.edge 139
          (.edge 175
           (.edge 229
            (.edge 205
             (.edge 172 (.combine 2 2 [(169,16)]) (.cut 16 ⟨835170,574237,683028,0⟩ .leaf .leaf .leaf .leaf)) (.cut 16 ⟨836085,574237,681199,0⟩ .leaf .leaf .leaf .leaf)) (.cut 16 ⟨836085,574237,681199,0⟩ .leaf .leaf (.combine 2 1 [(169,28)]) .leaf))
           (.edge 43
            (.cut 24 ⟨856251,545284,680989,0⟩ (.cut 16 ⟨836085,574237,681199,0⟩ .leaf .leaf .leaf .leaf) .leaf (.cut 28 ⟨855371,682728,0,0⟩ .leaf .leaf .leaf .leaf) .leaf) (.cut 24 ⟨856411,545284,680669,0⟩ .leaf .leaf .leaf .leaf)))
          (.edge 41
           (.edge 43
            (.cut 24 ⟨857550,545284,678391,0⟩ (.cut 16 ⟨836085,574237,681199,0⟩ .leaf .leaf .leaf .leaf) .leaf (.cut 28 ⟨855371,682728,0,0⟩ .leaf .leaf .leaf .leaf) .leaf)
            (.edge 2 (.cut 25 ⟨860084,548891,675926,0⟩ .leaf .leaf .leaf .leaf) (.cut 25 ⟨860917,548891,674260,0⟩ .leaf .leaf .leaf .leaf)))
           (.edge 25 (.cut 26 ⟨865601,533464,673944,0⟩ .leaf .leaf .leaf .leaf) (.cut 27 ⟨867655,534993,670996,0⟩ .leaf .leaf .leaf .leaf)))))))
      (.edge 3
       (.edge 43 (.edge 295 .leaf (.edge 29 .leaf .leaf)) (.edge 129 .leaf (.edge 25 .leaf .leaf))) (.edge 63 .leaf .leaf))))))

private theorem checked1023 :
    Branch.checkWith profiles rows1023 ⟨1,0,2,3⟩ extraEdges aux1023 tree1023 = true := by
  decide +kernel

private def rows1203 : List Joint := [Nine.Rows.p1, Nine.Rows.p9, Nine.Rows.s8, Nine.Rows.u9, Nine.Rows.v10, Nine.Rows.z4, Nine.Rows.z5, Nine.Rows.z6, Nine.Rows.z7, Nine.Rows.z10, Nine.Rows.z8, Nine.Rows.z9, Nine.Rows.z17, Nine.Rows.z18, Nine.Rows.z19, Nine.Rows.z20, Nine.Rows.z23, Nine.Rows.z39, Nine.Rows.z40, Nine.Rows.z41, Nine.Rows.z42, Nine.Rows.z43, Nine.Rows.z25, Nine.Rows.z44]

private theorem valid1203 : Multi.Verified rows1203 :=
  List.forall_mem_cons.mpr ⟨⟨Nine.Rows.p1_numeric, Nine.Rows.p1_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.p9_numeric, Nine.Rows.p9_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.s8_numeric, Nine.Rows.s8_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.u9_numeric, Nine.Rows.u9_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v10_numeric, Nine.Rows.v10_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.z4_numeric, Nine.Rows.z4_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.z5_numeric, Nine.Rows.z5_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.z6_numeric, Nine.Rows.z6_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.z7_numeric, Nine.Rows.z7_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.z10_numeric, Nine.Rows.z10_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.z8_numeric, Nine.Rows.z8_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.z9_numeric, Nine.Rows.z9_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.z17_numeric, Nine.Rows.z17_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.z18_numeric, Nine.Rows.z18_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.z19_numeric, Nine.Rows.z19_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.z20_numeric, Nine.Rows.z20_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.z23_numeric, Nine.Rows.z23_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.z39_numeric, Nine.Rows.z39_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.z40_numeric, Nine.Rows.z40_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.z41_numeric, Nine.Rows.z41_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.z42_numeric, Nine.Rows.z42_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.z43_numeric, Nine.Rows.z43_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.z25_numeric, Nine.Rows.z25_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.z44_numeric, Nine.Rows.z44_common⟩,
    by simp⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def tree1203 : Branch.Tree :=
  (.edge 103
   (.edge 28
    (.edge 14 (.edge 160 .leaf .leaf)
     (.edge 102 (.edge 264 (.edge 49 .leaf .leaf) (.edge 59 (.edge 71 .leaf .leaf) .leaf)) (.edge 57 (.edge 49 .leaf (.edge 88 .leaf .leaf)) (.edge 3 .leaf .leaf)))) (.edge 308 (.edge 38 .leaf (.edge 8 .leaf .leaf)) .leaf))
   (.edge 230
    (.edge 14 (.edge 160 .leaf (.edge 8 .leaf .leaf))
     (.edge 310 (.edge 59 (.edge 264 .leaf (.edge 71 .leaf .leaf)) .leaf)
      (.edge 57 (.edge 49 .leaf (.edge 78 (.edge 88 .leaf .leaf) .leaf)) (.edge 56 .leaf (.edge 237 (.edge 9 .leaf .leaf) .leaf)))))
    (.edge 48
     (.edge 310 (.edge 59 (.edge 264 .leaf (.edge 71 .leaf .leaf)) .leaf)
      (.edge 57 (.edge 120 (.edge 49 .leaf (.edge 88 .leaf .leaf)) .leaf) (.edge 56 .leaf (.edge 54 .leaf (.edge 9 .leaf .leaf)))))
     (.edge 2
      (.edge 22
       (.edge 30
        (.edge 126 .leaf
         (.edge 9
          (.edge 290 (.edge 55 .leaf (.combine 2 2 [(127,8),(169,9)])) (.edge 18 (.combine 2 2 [(127,8),(169,10)]) .leaf))
          (.edge 28
           (.edge 18 (.edge 29 (.combine 2 2 [(127,12),(169,10)]) (.combine 2 2 [(127,8),(169,10)])) (.combine 2 2 [(169,11)]))
           (.edge 18 (.cut 9 ⟨788638,577586,711648,0⟩ .leaf .leaf .leaf .leaf) (.combine 2 2 [(169,11)])))))
        (.edge 126 .leaf
         (.edge 26 (.cut 11 ⟨800387,636930,693339,0⟩ .leaf .leaf .leaf .leaf)
          (.edge 20
           (.cut 11 ⟨803717,636930,686680,0⟩ .leaf .leaf (.combine 2 1 [(21,4),(148,19)]) .leaf)
           (.edge 24
            (.cut 13 ⟨823070,575434,690414,0⟩ .leaf .leaf (.cut 25 ⟨826162,709617,0,0⟩ .leaf .leaf .leaf .leaf) .leaf)
            (.cut 13 ⟨823903,575434,688748,0⟩ .leaf .leaf (.combine 2 1 [(21,20),(148,21)]) .leaf))))))
       (.edge 17
        (.edge 126 .leaf
         (.edge 21
          (.edge 32
           (.edge 24
            (.cut 13 ⟨823897,575434,688760,0⟩ .leaf .leaf (.cut 25 ⟨826162,709617,0,0⟩ .leaf .leaf .leaf .leaf) .leaf)
            (.cut 13 ⟨824731,575434,687092,0⟩ .leaf .leaf (.combine 2 1 [(21,20),(148,21)]) .leaf))
           (.edge 19
            (.cut 13 ⟨825564,575434,685426,0⟩ .leaf .leaf (.combine 2 1 [(21,22),(148,23)]) .leaf)
            (.cut 14 ⟨832835,574237,687698,0⟩ .leaf .leaf (.cut 23 ⟨834723,699733,0,0⟩ .leaf .leaf .leaf .leaf) .leaf)))
          (.edge 27
           (.edge 183
            (.cut 14 ⟨833328,574237,686712,0⟩ .leaf .leaf (.cut 23 ⟨836335,698121,0,0⟩ .leaf .leaf .leaf .leaf) .leaf)
            (.edge 25
             (.cut 14 ⟨833669,574237,686030,0⟩ .leaf .leaf (.combine 2 1 [(21,24),(148,25)]) .leaf)
             (.edge 293
              (.cut 14 ⟨834328,574237,684712,0⟩ .leaf .leaf (.cut 25 ⟨839180,696599,0,0⟩ .leaf .leaf .leaf .leaf) .leaf)
              (.edge 170
               (.cut 14 ⟨834328,574237,684712,0⟩ .leaf .leaf (.combine 2 1 [(21,24),(148,25)]) .leaf)
               (.cut 14 ⟨834677,574237,684014,0⟩ .leaf .leaf (.combine 2 1 [(21,26),(148,25)]) .leaf)))))
           (.edge 293
            (.edge 183 (.cut 14 ⟨833328,574237,686712,0⟩ .leaf .leaf .leaf .leaf) (.cut 14 ⟨834328,574237,684712,0⟩ .leaf .leaf .leaf .leaf))
            (.edge 203
             (.edge 170 (.cut 14 ⟨834328,574237,684712,0⟩ .leaf .leaf .leaf .leaf) (.cut 14 ⟨835170,574237,683028,0⟩ .leaf .leaf .leaf .leaf))
             (.edge 127 (.cut 14 ⟨835742,574237,681884,0⟩ .leaf .leaf .leaf .leaf) (.cut 14 ⟨836085,574237,681199,0⟩ .leaf .leaf .leaf .leaf)))))))
        (.edge 127
         (.edge 126 .leaf
          (.edge 293
           (.edge 183 (.cut 14 ⟨833328,574237,686712,0⟩ .leaf .leaf .leaf .leaf) (.cut 14 ⟨834328,574237,684712,0⟩ .leaf .leaf .leaf .leaf))
           (.edge 203
            (.edge 170 (.cut 14 ⟨834328,574237,684712,0⟩ .leaf .leaf .leaf .leaf) (.cut 14 ⟨835170,574237,683028,0⟩ .leaf .leaf .leaf .leaf)) (.cut 14 ⟨835742,574237,681884,0⟩ .leaf .leaf .leaf .leaf))))
         (.edge 137
          (.edge 173
           (.edge 227
            (.edge 203
             (.edge 170 (.cut 14 ⟨834328,574237,684712,0⟩ .leaf .leaf .leaf .leaf) (.cut 14 ⟨835170,574237,683028,0⟩ .leaf .leaf .leaf .leaf)) (.cut 14 ⟨836085,574237,681199,0⟩ .leaf .leaf .leaf .leaf)) (.cut 14 ⟨836085,574237,681199,0⟩ .leaf .leaf .leaf .leaf))
           (.edge 41
            (.cut 15 ⟨856251,545284,680989,0⟩ .leaf .leaf (.cut 15 ⟨860038,545284,673415,0⟩ .leaf .leaf .leaf .leaf) .leaf) (.cut 15 ⟨856411,545284,680669,0⟩ .leaf .leaf .leaf .leaf)))
          (.edge 39
           (.edge 41
            (.cut 15 ⟨857550,545284,678391,0⟩ (.cut 14 ⟨836085,574237,681199,0⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf)
            (.edge 0 (.cut 16 ⟨860084,548891,675926,0⟩ .leaf .leaf .leaf .leaf) (.cut 16 ⟨860917,548891,674260,0⟩ .leaf .leaf .leaf .leaf)))
           (.edge 23 (.cut 17 ⟨865601,533464,673944,0⟩ .leaf .leaf .leaf .leaf) (.cut 18 ⟨867655,534993,670996,0⟩ .leaf .leaf .leaf .leaf))))))) (.edge 1 (.edge 41 .leaf .leaf) (.edge 61 .leaf .leaf))))))

private theorem checked1203 :
    Branch.checkWith profiles rows1203 ⟨1,2,0,3⟩ edgesUsed [] tree1203 = true := by
  decide +kernel

def remaining6 : List Quad := [
  ⟨0,1,3,2⟩, ⟨0,2,3,1⟩, ⟨0,3,1,2⟩, ⟨2,0,3,1⟩, ⟨3,0,2,1⟩,
  ⟨3,1,2,0⟩]

theorem remaining6_length : remaining6.length = 6 := by decide +kernel

theorem remaining6_nodup : remaining6.Nodup := by decide +kernel

theorem remaining6_subset {q : Quad} (hq : q ∈ remaining6) : q ∈ remaining8 := by
  have h : ∀ p ∈ remaining6, p ∈ remaining8 := by decide +kernel
  exact h q hq

theorem mem_remaining6 {n j : ℕ} (hij : 9 < j) (hj : j ≤ n/2) {pos : ℕ → ℕ}
    (ht : ∀ p, pos p < 9) (hd : ∀ p, top n 9 p ∣ n-pos p)
    (hbad : ¬∃ q : ℕ, q.Prime ∧ 9 ≤ q ∧ q ∣ Nat.gcd (n.choose 9) (n.choose j))
    (hr : NineRestrictions n) : Quad.pack pos ∈ remaining6 := by
  have hn14 : 14 ≤ n := by omega
  have hn9 : 9 ≤ n := le_trans (by decide) hn14
  have hfs : ∀ f ∈ profiles, f.bound n pos :=
    List.forall_mem_cons.mpr ⟨P54.bound hij hj ht hd hbad,
      List.forall_mem_cons.mpr ⟨P99.bound hij hj ht hd hbad,
        List.forall_mem_cons.mpr ⟨P164.bound hij hj ht hd hbad, by simp⟩⟩⟩
  have he : Holds n edgesUsed :=
    holds_append (PairBounds.verified hr.1 hn14) <|
      holds_append (MoreEdges.verified hr.1 hn14) (Multi.baseEdges_hold hr.1 hn14)
  have he' : Holds n extraEdges := holds_append (TwoThree.verified hr.1 hn14) he
  have hc : ∀ p ∈ remaining8,
      p ≠ ⟨1,0,2,3⟩ → p ≠ ⟨1,2,0,3⟩ →
      p ∈ remaining6 := by decide +kernel
  have ha1023 : Combine.RowsHold (levels n) aux1023 :=
    Combine.RowsHold.cons (Gain.cut0_holds hr.1 hn9) <|
    Combine.RowsHold.cons (Gain.cut1_holds hr.1 hn9) <|
    Combine.RowsHold.cons (Gain.cut2_holds hr.1 hn9) <|
    Combine.RowsHold.cons (Gain.cut3_holds hr.1 hn9) <|
    Combine.RowsHold.cons (Gain.cut4_holds hr.1 hn9) <|
    Combine.RowsHold.cons (Gain.cut5_holds hr.1 hn9) <|
    Combine.RowsHold.cons (Gain.cut6_holds hr.1 hn9) <|
    Combine.RowsHold.cons (Gain.cut7_holds hr.1 hn9) <|
    Combine.RowsHold.cons (Gain.cut9_holds hr.1 hn9) <|
    Combine.RowsHold.nil _
  exact hc _ (mem_remaining8 hij hj ht hd hbad hr)
    (Branch.excludeWith hn14 ht hd hr hfs valid1023 he' ha1023 checked1023)
    (Branch.excludeWith hn14 ht hd hr hfs valid1203 he (Combine.RowsHold.nil _) checked1203)

end Erdos699.Peaks.Nine.Portfolio
