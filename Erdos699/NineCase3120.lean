module

public import Erdos699.NineJointPairsCover
public import Erdos699.NineCase3120Rows1
public import Erdos699.NineCase3120Rows2

/-!
# Exclusion of the permutation (3, 1, 2, 0)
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

private def rows3120 : List Joint := [Nine.Rows.p6, Nine.Rows.s4, Nine.Rows.u2, Nine.Rows.u5, Nine.Rows.v13, Nine.Rows.v29, Nine.Rows.v62, Nine.Rows.v71, Nine.Rows.c3120r1, Nine.Rows.c3120r2, Nine.Rows.c3120r3, Nine.Rows.c3120r4, Nine.Rows.c3120r5, Nine.Rows.c3120r6, Nine.Rows.c3120r7, Nine.Rows.c3120r8, Nine.Rows.c3120r9, Nine.Rows.c3120r10, Nine.Rows.c3120r11, Nine.Rows.c3120r12, Nine.Rows.c3120r13, Nine.Rows.c3120r14, Nine.Rows.c3120r15, Nine.Rows.c3120r16, Nine.Rows.c3120r17, Nine.Rows.c3120r18, Nine.Rows.c3120r19, Nine.Rows.c3120r20, Nine.Rows.c3120r21, Nine.Rows.c3120r22, Nine.Rows.c3120r23, Nine.Rows.c3120r24, Nine.Rows.c3120r25, Nine.Rows.c3120r26, Nine.Rows.c3120r27, Nine.Rows.c3120r28, Nine.Rows.c3120r29]

private theorem valid3120 : Multi.Verified rows3120 :=
  List.forall_mem_cons.mpr ⟨⟨Nine.Rows.p6_numeric, Nine.Rows.p6_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.s4_numeric, Nine.Rows.s4_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.u2_numeric, Nine.Rows.u2_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.u5_numeric, Nine.Rows.u5_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v13_numeric, Nine.Rows.v13_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v29_numeric, Nine.Rows.v29_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v62_numeric, Nine.Rows.v62_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v71_numeric, Nine.Rows.v71_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c3120r1_numeric, Nine.Rows.c3120r1_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c3120r2_numeric, Nine.Rows.c3120r2_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c3120r3_numeric, Nine.Rows.c3120r3_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c3120r4_numeric, Nine.Rows.c3120r4_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c3120r5_numeric, Nine.Rows.c3120r5_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c3120r6_numeric, Nine.Rows.c3120r6_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c3120r7_numeric, Nine.Rows.c3120r7_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c3120r8_numeric, Nine.Rows.c3120r8_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c3120r9_numeric, Nine.Rows.c3120r9_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c3120r10_numeric, Nine.Rows.c3120r10_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c3120r11_numeric, Nine.Rows.c3120r11_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c3120r12_numeric, Nine.Rows.c3120r12_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c3120r13_numeric, Nine.Rows.c3120r13_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c3120r14_numeric, Nine.Rows.c3120r14_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c3120r15_numeric, Nine.Rows.c3120r15_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c3120r16_numeric, Nine.Rows.c3120r16_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c3120r17_numeric, Nine.Rows.c3120r17_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c3120r18_numeric, Nine.Rows.c3120r18_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c3120r19_numeric, Nine.Rows.c3120r19_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c3120r20_numeric, Nine.Rows.c3120r20_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c3120r21_numeric, Nine.Rows.c3120r21_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c3120r22_numeric, Nine.Rows.c3120r22_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c3120r23_numeric, Nine.Rows.c3120r23_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c3120r24_numeric, Nine.Rows.c3120r24_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c3120r25_numeric, Nine.Rows.c3120r25_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c3120r26_numeric, Nine.Rows.c3120r26_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c3120r27_numeric, Nine.Rows.c3120r27_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c3120r28_numeric, Nine.Rows.c3120r28_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c3120r29_numeric, Nine.Rows.c3120r29_common⟩,
    by simp⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def tree3120 : Branch.Tree :=
  (.edge 103
   (.edge 28
    (.edge 14
     (.edge 160
      (.edge 36 (.edge 81 (.edge 100 .leaf .leaf) .leaf) (.edge 107 .leaf (.edge 13 .leaf .leaf))) (.edge 8 .leaf .leaf)) (.edge 102 (.edge 264 .leaf .leaf) (.edge 57 .leaf (.edge 3 .leaf .leaf))))
    (.edge 308
     (.edge 38
      (.edge 36
       (.edge 81 (.edge 100 (.edge 83 .leaf .leaf) (.combine 2 2 [(127,11),(169,3),(84,12)])) (.edge 63 (.edge 34 .leaf .leaf) .leaf))
       (.edge 63
        (.edge 162
         (.edge 34
          (.edge 33
           (.cut 6 ⟨0,793964,359754,865897⟩ .leaf (.combine 2 2 [(169,26),(211,12)]) .leaf .leaf) .leaf)
          (.edge 33
           (.edge 84
            (.edge 86
             (.cut 6 ⟨0,799443,359754,854939⟩ .leaf (.cut 30 ⟨0,761665,373020,853811⟩ .leaf .leaf .leaf .leaf) .leaf .leaf)
             (.cut 6 ⟨0,799162,359754,855501⟩ .leaf (.cut 30 ⟨0,761572,373020,853997⟩ .leaf .leaf .leaf .leaf) .leaf .leaf))
            (.cut 24 ⟨0,789891,351918,848784⟩ .leaf (.cut 30 ⟨0,758481,373020,860179⟩ .leaf .leaf .leaf .leaf) .leaf .leaf))
           (.edge 84
            (.edge 86
             (.cut 19 ⟨0,803607,359542,846342⟩ .leaf (.cut 30 ⟨0,767308,373020,842525⟩ .leaf .leaf .leaf .leaf) .leaf .leaf)
             (.cut 19 ⟨0,803327,359542,846902⟩ .leaf (.cut 30 ⟨0,767214,373020,842713⟩ .leaf .leaf .leaf .leaf) .leaf .leaf))
            (.cut 24 ⟨0,794145,351918,840276⟩ .leaf (.cut 30 ⟨0,764154,373020,848833⟩ .leaf .leaf .leaf .leaf) .leaf .leaf))))
         (.edge 31
          (.edge 84
           (.edge 86
            (.edge 107
             (.cut 19 ⟨0,804439,359542,844678⟩ .leaf (.cut 30 ⟨0,768416,373020,840309⟩ .leaf .leaf .leaf .leaf) .leaf .leaf)
             (.cut 19 ⟨0,804442,359542,844672⟩ .leaf (.cut 30 ⟨0,768421,373020,840299⟩ .leaf .leaf .leaf .leaf) .leaf .leaf))
            (.edge 107
             (.cut 19 ⟨0,804158,359542,845240⟩ .leaf (.cut 30 ⟨0,768323,373020,840495⟩ .leaf .leaf .leaf .leaf) .leaf .leaf)
             (.cut 19 ⟨0,804161,359542,845234⟩ .leaf (.cut 30 ⟨0,768327,373020,840487⟩ .leaf .leaf .leaf .leaf) .leaf .leaf)))
           (.edge 107
            (.cut 24 ⟨0,794977,351918,838612⟩ .leaf (.cut 30 ⟨0,765262,373020,846617⟩ .leaf .leaf .leaf .leaf) .leaf .leaf)
            (.cut 24 ⟨0,794980,351918,838606⟩ .leaf (.cut 30 ⟨0,765267,373020,846607⟩ .leaf .leaf .leaf .leaf) .leaf .leaf)))
          (.edge 5
           (.edge 13
            (.cut 24 ⟨0,795404,351918,837758⟩ .leaf (.cut 30 ⟨0,769183,373020,838776⟩ .leaf .leaf .leaf .leaf) .leaf .leaf)
            (.edge 45
             (.cut 24 ⟨0,796571,351918,835424⟩ .leaf (.cut 30 ⟨0,769183,373020,838776⟩ .leaf .leaf .leaf .leaf) .leaf .leaf)
             (.cut 24 ⟨0,798231,351918,832104⟩ .leaf (.cut 17 ⟨0,774691,338908,819521⟩ .leaf .leaf .leaf .leaf) .leaf .leaf)))
           (.edge 84
            (.edge 86
             (.cut 24 ⟨0,799897,351918,828772⟩ .leaf (.cut 30 ⟨0,769183,373020,838776⟩ .leaf .leaf .leaf .leaf) .leaf .leaf)
             (.cut 24 ⟨0,799616,351918,829334⟩ .leaf (.cut 30 ⟨0,769183,373020,838776⟩ .leaf .leaf .leaf .leaf) .leaf .leaf))
            (.cut 24 ⟨0,798765,351918,831036⟩ .leaf (.cut 30 ⟨0,769183,373020,838776⟩ .leaf .leaf .leaf .leaf) .leaf .leaf))))) (.edge 162 (.edge 34 .leaf .leaf) (.edge 31 .leaf .leaf))))
      (.edge 8
       (.edge 94
        (.edge 63
         (.edge 5
          (.edge 160
           (.edge 46
            (.cut 24 ⟨0,799283,351918,830000⟩ .leaf (.cut 17 ⟨0,774691,338908,819521⟩ .leaf .leaf .leaf .leaf) .leaf .leaf)
            (.cut 24 ⟨0,799924,351918,828718⟩ .leaf
             (.cut 17 ⟨0,774691,338908,819521⟩ .leaf (.cut 30 ⟨0,766808,373020,843525⟩ .leaf .leaf .leaf .leaf) .leaf .leaf) .leaf .leaf)) (.cut 17 ⟨0,788539,338908,791825⟩ .leaf .leaf .leaf .leaf))
          (.edge 84
           (.edge 86 (.cut 24 ⟨0,803775,351918,821016⟩ .leaf .leaf .leaf .leaf) (.cut 24 ⟨0,803495,351918,821576⟩ .leaf .leaf .leaf .leaf)) (.cut 24 ⟨0,802643,351918,823280⟩ .leaf .leaf .leaf .leaf))) .leaf)
        (.edge 63
         (.edge 5
          (.edge 40
           (.edge 42
            (.edge 43
             (.edge 11
              (.edge 232 (.combine 2 2 [(127,16),(169,17)])
               (.cut 17 ⟨0,783332,338908,802239⟩ .leaf
                (.cut 28 ⟨0,0,594769,808631⟩ .leaf .leaf .leaf (.cut 37 ⟨0,0,619943,764490⟩ .leaf .leaf .leaf .leaf)) .leaf
                (.cut 29 ⟨0,787642,337666,792267⟩ .leaf (.combine 2 2 [(127,37),(169,38)]) .leaf .leaf)))
              (.edge 232 (.combine 2 2 [(127,16),(169,17)])
               (.cut 17 ⟨0,784165,338908,800573⟩ .leaf (.cut 28 ⟨0,0,594769,808631⟩ .leaf .leaf .leaf (.combine 2 2 [(127,35),(169,39)])) .leaf .leaf)))
             (.edge 232 (.combine 2 2 [(127,16),(169,17)])
              (.cut 17 ⟨0,785832,338908,797239⟩ .leaf (.cut 28 ⟨0,0,594769,808631⟩ .leaf .leaf .leaf (.combine 2 2 [(127,35),(169,36)])) .leaf .leaf)))
            (.edge 16
             (.edge 232 (.combine 2 2 [(127,16),(169,17)])
              (.cut 17 ⟨0,787498,338908,793907⟩ .leaf (.cut 29 ⟨0,779509,337666,808533⟩ .leaf .leaf .leaf .leaf) .leaf .leaf))
             (.edge 232 (.combine 2 2 [(127,16),(169,17)])
              (.cut 17 ⟨0,788332,338908,792239⟩ .leaf (.combine 2 2 [(127,28),(169,29)]) .leaf .leaf))))
           (.edge 52
            (.edge 15
             (.edge 232 (.cut 17 ⟨0,788824,338908,791255⟩ .leaf .leaf .leaf .leaf)
              (.cut 17 ⟨0,789165,338908,790573⟩ .leaf (.combine 2 2 [(127,16),(169,17)]) .leaf .leaf))
             (.edge 232 (.cut 17 ⟨0,789657,338908,789589⟩ .leaf .leaf .leaf .leaf)
              (.cut 17 ⟨0,789998,338908,788907⟩ .leaf (.combine 2 2 [(127,16),(169,17)]) .leaf .leaf)))
            (.edge 232 (.cut 17 ⟨0,791324,338908,786255⟩ .leaf .leaf .leaf .leaf)
             (.cut 17 ⟨0,791665,338908,785573⟩ .leaf (.combine 2 2 [(127,16),(169,17)]) .leaf (.cut 17 ⟨0,795235,338908,778434⟩ .leaf .leaf .leaf (.combine 2 2 [(169,34)]))))))
          (.edge 84 (.edge 86 (.combine 2 2 [(169,13)]) (.combine 2 2 [(169,13)])) (.combine 2 2 [(169,13)]))) .leaf))
       (.edge 108
        (.edge 63
         (.edge 75 .leaf (.edge 76 (.combine 2 1 [(148,14),(21,4)]) (.combine 2 1 [(148,15),(21,4)]))) .leaf) (.edge 11 .leaf .leaf))))
     (.edge 111
      (.edge 81
       (.edge 100 (.edge 83 (.cut 21 ⟨0,827514,312543,917434⟩ .leaf .leaf .leaf .leaf) .leaf)
        (.edge 4
         (.edge 36 (.cut 23 ⟨0,808756,379966,869712⟩ .leaf .leaf .leaf .leaf)
          (.edge 10
           (.edge 33
            (.cut 25 ⟨0,815042,364011,862953⟩ .leaf (.cut 33 ⟨0,776597,369093,869578⟩ .leaf .leaf .leaf .leaf) .leaf .leaf) (.edge 107 .leaf .leaf))
           (.edge 35 (.cut 18 ⟨0,812617,376876,858028⟩ .leaf .leaf .leaf .leaf) (.cut 23 ⟨0,818104,379966,851016⟩ .leaf .leaf .leaf .leaf))))
         (.edge 36 (.cut 21 ⟨0,825491,382544,851479⟩ .leaf .leaf .leaf .leaf) (.cut 22 ⟨0,832305,365356,830248⟩ .leaf .leaf .leaf .leaf))))
       (.edge 73
        (.edge 4
         (.edge 34
          (.edge 10
           (.edge 36 .leaf
            (.edge 33
             (.cut 25 ⟨0,815042,364011,862953⟩ .leaf (.cut 33 ⟨0,776597,369093,869578⟩ .leaf .leaf .leaf .leaf) .leaf .leaf)
             (.edge 107 (.edge 162 .leaf .leaf)
              (.edge 106 (.cut 19 ⟨0,805105,359542,843346⟩ .leaf .leaf .leaf .leaf) (.cut 6 ⟨0,812539,359754,828747⟩ .leaf .leaf .leaf .leaf)))))
           (.edge 36 .leaf
            (.edge 35
             (.cut 18 ⟨0,812617,376876,858028⟩ .leaf (.combine 2 2 [(169,27),(211,12)]) .leaf .leaf) (.cut 23 ⟨0,818104,379966,851016⟩ .leaf .leaf .leaf .leaf))))
          (.edge 10
           (.edge 33
            (.cut 18 ⟨0,817262,376876,848738⟩ .leaf (.cut 33 ⟨0,782815,369093,857142⟩ .leaf .leaf .leaf .leaf) .leaf .leaf)
            (.edge 107
             (.edge 162 (.cut 6 ⟨0,811704,359754,830417⟩ .leaf .leaf .leaf .leaf) (.cut 6 ⟨0,812536,359754,828753⟩ .leaf .leaf .leaf .leaf))
             (.edge 106
              (.cut 19 ⟨0,805105,359542,843346⟩ .leaf (.cut 31 ⟨0,783201,367389,854417⟩ .leaf .leaf .leaf .leaf) .leaf .leaf)
              (.cut 6 ⟨0,812539,359754,828747⟩ .leaf (.cut 33 ⟨0,786330,369093,850112⟩ .leaf .leaf .leaf .leaf) .leaf .leaf))))
           (.edge 35
            (.cut 18 ⟨0,818096,376876,847070⟩ .leaf (.cut 33 ⟨0,783093,369093,856586⟩ .leaf .leaf .leaf .leaf) .leaf .leaf) (.cut 23 ⟨0,823583,379966,840058⟩ .leaf .leaf .leaf .leaf))))
         (.edge 37
          (.edge 36 .leaf
           (.edge 12 (.cut 22 ⟨0,832305,365356,830248⟩ .leaf .leaf .leaf .leaf) (.cut 22 ⟨0,826369,365356,842120⟩ .leaf .leaf .leaf .leaf)))
          (.edge 34 (.edge 36 .leaf (.cut 21 ⟨0,826824,382544,848813⟩ .leaf .leaf .leaf .leaf)) (.cut 21 ⟨0,832303,382544,837855⟩ .leaf .leaf .leaf .leaf))))
        (.edge 63
         (.edge 34
          (.edge 36 .leaf
           (.edge 33
            (.cut 6 ⟨0,797089,359754,859647⟩ .leaf (.combine 2 2 [(169,26),(211,12)]) .leaf .leaf)
            (.edge 107 (.edge 162 .leaf .leaf)
             (.edge 106 (.cut 19 ⟨0,805105,359542,843346⟩ .leaf .leaf .leaf .leaf) (.cut 19 ⟨0,807567,359542,838422⟩ .leaf .leaf .leaf .leaf)))))
          (.edge 33
           (.edge 86
            (.edge 101
             (.cut 6 ⟨0,802567,359754,848691⟩ .leaf (.cut 30 ⟨0,762707,373020,851727⟩ .leaf .leaf .leaf .leaf) .leaf .leaf)
             (.cut 6 ⟨0,801706,359754,850413⟩ .leaf (.cut 30 ⟨0,762420,373020,852301⟩ .leaf .leaf .leaf .leaf) .leaf .leaf))
            (.edge 84
             (.cut 6 ⟨0,799162,359754,855501⟩ .leaf (.cut 30 ⟨0,761572,373020,853997⟩ .leaf .leaf .leaf .leaf) .leaf .leaf)
             (.cut 24 ⟨0,789891,351918,848784⟩ .leaf (.cut 30 ⟨0,758481,373020,860179⟩ .leaf .leaf .leaf .leaf) .leaf .leaf)))
           (.edge 86
            (.edge 101
             (.edge 107
              (.edge 162
               (.cut 19 ⟨0,806732,359542,840092⟩ .leaf (.cut 31 ⟨0,782909,367389,855001⟩ .leaf .leaf .leaf .leaf) .leaf .leaf)
               (.cut 19 ⟨0,807563,359542,838430⟩ .leaf (.cut 32 ⟨0,784165,367775,852932⟩ .leaf .leaf .leaf .leaf) .leaf .leaf))
              (.edge 106
               (.cut 19 ⟨0,805105,359542,843346⟩ .leaf (.cut 31 ⟨0,783201,367389,854417⟩ .leaf .leaf .leaf .leaf) .leaf .leaf)
               (.cut 19 ⟨0,807567,359542,838422⟩ .leaf (.cut 32 ⟨0,784169,367775,852924⟩ .leaf .leaf .leaf .leaf) .leaf .leaf)))
             (.edge 107
              (.edge 162
               (.cut 19 ⟨0,805871,359542,841814⟩ .leaf (.cut 31 ⟨0,782622,367389,855575⟩ .leaf .leaf .leaf .leaf) .leaf .leaf)
               (.cut 19 ⟨0,806702,359542,840152⟩ .leaf (.cut 32 ⟨0,783878,367775,853506⟩ .leaf .leaf .leaf .leaf) .leaf .leaf))
              (.edge 106
               (.cut 19 ⟨0,805105,359542,843346⟩ .leaf (.cut 31 ⟨0,783201,367389,854417⟩ .leaf .leaf .leaf .leaf) .leaf .leaf)
               (.cut 19 ⟨0,806705,359542,840146⟩ .leaf (.cut 32 ⟨0,783882,367775,853498⟩ .leaf .leaf .leaf .leaf) .leaf .leaf))))
            (.edge 107
             (.edge 162
              (.edge 84
               (.cut 19 ⟨0,803327,359542,846902⟩ .leaf (.cut 30 ⟨0,767214,373020,842713⟩ .leaf .leaf .leaf .leaf) .leaf .leaf)
               (.cut 24 ⟨0,794145,351918,840276⟩ .leaf (.cut 30 ⟨0,764154,373020,848833⟩ .leaf .leaf .leaf .leaf) .leaf .leaf))
              (.edge 84
               (.cut 19 ⟨0,804158,359542,845240⟩ .leaf (.cut 30 ⟨0,768323,373020,840495⟩ .leaf .leaf .leaf .leaf) .leaf .leaf)
               (.cut 24 ⟨0,794977,351918,838612⟩ .leaf (.cut 30 ⟨0,765262,373020,846617⟩ .leaf .leaf .leaf .leaf) .leaf .leaf)))
             (.edge 84
              (.cut 19 ⟨0,804161,359542,845234⟩ .leaf (.cut 30 ⟨0,768327,373020,840487⟩ .leaf .leaf .leaf .leaf) .leaf .leaf)
              (.cut 24 ⟨0,794980,351918,838606⟩ .leaf (.cut 30 ⟨0,765267,373020,846607⟩ .leaf .leaf .leaf .leaf) .leaf .leaf)))))) (.edge 34 .leaf (.edge 33 .leaf .leaf)))))
      (.edge 7
       (.edge 112
        (.edge 4
         (.edge 10
          (.edge 33
           (.cut 25 ⟨0,815259,364011,862519⟩ .leaf (.cut 33 ⟨0,776886,369093,869000⟩ .leaf .leaf .leaf .leaf) .leaf .leaf) .leaf)
          (.edge 35 (.cut 18 ⟨0,812834,376876,857594⟩ .leaf .leaf .leaf .leaf) (.cut 23 ⟨0,818321,379966,850582⟩ .leaf .leaf .leaf .leaf))) (.cut 20 ⟨0,852536,368710,833827⟩ .leaf .leaf .leaf .leaf)) (.edge 72 .leaf .leaf))
       (.edge 73
        (.edge 4
         (.edge 34
          (.edge 10
           (.edge 33
            (.cut 25 ⟨0,815259,364011,862519⟩ .leaf (.cut 33 ⟨0,776886,369093,869000⟩ .leaf .leaf .leaf .leaf) .leaf .leaf)
            (.edge 107 (.edge 162 .leaf .leaf)
             (.edge 106 (.cut 19 ⟨0,805105,359542,843346⟩ .leaf .leaf .leaf .leaf) (.cut 6 ⟨0,812539,359754,828747⟩ .leaf .leaf .leaf .leaf))))
           (.edge 35
            (.cut 18 ⟨0,812834,376876,857594⟩ .leaf (.combine 2 2 [(169,27),(211,12)]) .leaf .leaf) (.cut 23 ⟨0,818321,379966,850582⟩ .leaf .leaf .leaf .leaf)))
          (.edge 10
           (.edge 33
            (.cut 18 ⟨0,817262,376876,848738⟩ .leaf (.cut 33 ⟨0,782815,369093,857142⟩ .leaf .leaf .leaf .leaf) .leaf .leaf)
            (.edge 107
             (.edge 162 (.cut 6 ⟨0,811704,359754,830417⟩ .leaf .leaf .leaf .leaf) (.cut 6 ⟨0,812536,359754,828753⟩ .leaf .leaf .leaf .leaf))
             (.edge 106
              (.cut 19 ⟨0,805105,359542,843346⟩ .leaf (.cut 31 ⟨0,783201,367389,854417⟩ .leaf .leaf .leaf .leaf) .leaf .leaf)
              (.cut 6 ⟨0,812539,359754,828747⟩ .leaf (.cut 33 ⟨0,786330,369093,850112⟩ .leaf .leaf .leaf .leaf) .leaf .leaf))))
           (.edge 35
            (.cut 18 ⟨0,818096,376876,847070⟩ .leaf (.cut 33 ⟨0,783093,369093,856586⟩ .leaf .leaf .leaf .leaf) .leaf .leaf) (.cut 23 ⟨0,823583,379966,840058⟩ .leaf .leaf .leaf .leaf))))
         (.edge 37
          (.edge 12 (.cut 22 ⟨0,833158,365356,828542⟩ .leaf .leaf .leaf .leaf) (.cut 22 ⟨0,826586,365356,841686⟩ .leaf .leaf .leaf .leaf))
          (.edge 34 (.cut 21 ⟨0,827041,382544,848379⟩ .leaf .leaf .leaf .leaf) (.cut 21 ⟨0,832303,382544,837855⟩ .leaf .leaf .leaf .leaf))))
        (.edge 63
         (.edge 34
          (.edge 33
           (.cut 6 ⟨0,797306,359754,859213⟩ .leaf (.combine 2 2 [(169,26),(211,12)]) .leaf .leaf)
           (.edge 107 (.edge 162 .leaf .leaf)
            (.edge 106 (.cut 19 ⟨0,805105,359542,843346⟩ .leaf .leaf .leaf .leaf) (.cut 19 ⟨0,807567,359542,838422⟩ .leaf .leaf .leaf .leaf))))
          (.edge 33
           (.edge 86
            (.edge 101
             (.cut 6 ⟨0,802567,359754,848691⟩ .leaf (.cut 30 ⟨0,762707,373020,851727⟩ .leaf .leaf .leaf .leaf) .leaf .leaf)
             (.cut 6 ⟨0,801706,359754,850413⟩ .leaf (.cut 30 ⟨0,762420,373020,852301⟩ .leaf .leaf .leaf .leaf) .leaf .leaf))
            (.edge 84
             (.cut 6 ⟨0,799162,359754,855501⟩ .leaf (.cut 30 ⟨0,761572,373020,853997⟩ .leaf .leaf .leaf .leaf) .leaf .leaf)
             (.cut 24 ⟨0,789891,351918,848784⟩ .leaf (.cut 30 ⟨0,758481,373020,860179⟩ .leaf .leaf .leaf .leaf) .leaf .leaf)))
           (.edge 86
            (.edge 101
             (.edge 107
              (.edge 162
               (.cut 19 ⟨0,806732,359542,840092⟩ .leaf (.cut 31 ⟨0,782909,367389,855001⟩ .leaf .leaf .leaf .leaf) .leaf .leaf)
               (.cut 19 ⟨0,807563,359542,838430⟩ .leaf (.cut 32 ⟨0,784165,367775,852932⟩ .leaf .leaf .leaf .leaf) .leaf .leaf))
              (.edge 106
               (.cut 19 ⟨0,805105,359542,843346⟩ .leaf (.cut 31 ⟨0,783201,367389,854417⟩ .leaf .leaf .leaf .leaf) .leaf .leaf)
               (.cut 19 ⟨0,807567,359542,838422⟩ .leaf (.cut 32 ⟨0,784169,367775,852924⟩ .leaf .leaf .leaf .leaf) .leaf .leaf)))
             (.edge 107
              (.edge 162
               (.cut 19 ⟨0,805871,359542,841814⟩ .leaf (.cut 31 ⟨0,782622,367389,855575⟩ .leaf .leaf .leaf .leaf) .leaf .leaf)
               (.cut 19 ⟨0,806702,359542,840152⟩ .leaf (.cut 32 ⟨0,783878,367775,853506⟩ .leaf .leaf .leaf .leaf) .leaf .leaf))
              (.edge 106
               (.cut 19 ⟨0,805105,359542,843346⟩ .leaf (.cut 31 ⟨0,783201,367389,854417⟩ .leaf .leaf .leaf .leaf) .leaf .leaf)
               (.cut 19 ⟨0,806705,359542,840146⟩ .leaf (.cut 32 ⟨0,783882,367775,853498⟩ .leaf .leaf .leaf .leaf) .leaf .leaf))))
            (.edge 107
             (.edge 162
              (.edge 84
               (.cut 19 ⟨0,803327,359542,846902⟩ .leaf (.cut 30 ⟨0,767214,373020,842713⟩ .leaf .leaf .leaf .leaf) .leaf .leaf)
               (.cut 24 ⟨0,794145,351918,840276⟩ .leaf (.cut 30 ⟨0,764154,373020,848833⟩ .leaf .leaf .leaf .leaf) .leaf .leaf))
              (.edge 84
               (.cut 19 ⟨0,804158,359542,845240⟩ .leaf (.cut 30 ⟨0,768323,373020,840495⟩ .leaf .leaf .leaf .leaf) .leaf .leaf)
               (.cut 24 ⟨0,794977,351918,838612⟩ .leaf (.cut 30 ⟨0,765262,373020,846617⟩ .leaf .leaf .leaf .leaf) .leaf .leaf)))
             (.edge 84
              (.cut 19 ⟨0,804161,359542,845234⟩ .leaf (.cut 30 ⟨0,768327,373020,840487⟩ .leaf .leaf .leaf .leaf) .leaf .leaf)
              (.cut 24 ⟨0,794980,351918,838606⟩ .leaf (.cut 30 ⟨0,765267,373020,846607⟩ .leaf .leaf .leaf .leaf) .leaf .leaf)))))) (.edge 34 .leaf (.edge 33 .leaf .leaf))))))))
   (.edge 230
    (.edge 14
     (.edge 160
      (.edge 36 (.edge 212 (.edge 100 .leaf .leaf) .leaf)
       (.edge 107 (.edge 34 .leaf .leaf) (.edge 13 (.edge 31 .leaf .leaf) (.edge 38 .leaf .leaf)))) (.edge 8 .leaf (.edge 97 .leaf .leaf)))
     (.edge 310 (.edge 59 (.edge 264 .leaf .leaf) .leaf) (.edge 57 .leaf (.edge 56 .leaf .leaf))))
    (.edge 48 (.edge 310 .leaf (.edge 57 .leaf .leaf)) (.edge 2 .leaf (.edge 1 .leaf .leaf)))))

private theorem checked3120 :
    Branch.checkWith profiles rows3120 ⟨3,1,2,0⟩ edgesUsed [] tree3120 = true := by
  decide +kernel

def remaining5 : List Quad := [
  ⟨0,1,3,2⟩, ⟨0,2,3,1⟩, ⟨0,3,1,2⟩, ⟨2,0,3,1⟩, ⟨3,0,2,1⟩]

theorem remaining5_length : remaining5.length = 5 := by decide +kernel

theorem remaining5_nodup : remaining5.Nodup := by decide +kernel

theorem remaining5_subset {q : Quad} (hq : q ∈ remaining5) : q ∈ remaining6 := by
  have h : ∀ p ∈ remaining5, p ∈ remaining6 := by decide +kernel
  exact h q hq

theorem mem_remaining5 {n j : ℕ} (hij : 9 < j) (hj : j ≤ n/2) {pos : ℕ → ℕ}
    (ht : ∀ p, pos p < 9) (hd : ∀ p, top n 9 p ∣ n-pos p)
    (hbad : ¬∃ q : ℕ, q.Prime ∧ 9 ≤ q ∧ q ∣ Nat.gcd (n.choose 9) (n.choose j))
    (hr : NineRestrictions n) : Quad.pack pos ∈ remaining5 := by
  have hn14 : 14 ≤ n := by omega
  have hn9 : 9 ≤ n := le_trans (by decide) hn14
  have hfs : ∀ f ∈ profiles, f.bound n pos :=
    List.forall_mem_cons.mpr ⟨P54.bound hij hj ht hd hbad,
      List.forall_mem_cons.mpr ⟨P99.bound hij hj ht hd hbad,
        List.forall_mem_cons.mpr ⟨P164.bound hij hj ht hd hbad, by simp⟩⟩⟩
  have he : Holds n edgesUsed :=
    holds_append (PairBounds.verified hr.1 hn14) <|
        holds_append (MoreEdges.verified hr.1 hn14) (Multi.baseEdges_hold hr.1 hn14)
  have hc : ∀ p ∈ remaining6,
      p ≠ ⟨3,1,2,0⟩ →
      p ∈ remaining5 := by decide +kernel
  exact hc _ (mem_remaining6 hij hj ht hd hbad hr)
    (Branch.excludeWith hn14 ht hd hr hfs valid3120 he (Combine.RowsHold.nil _) checked3120)

end Erdos699.Peaks.Nine.Portfolio
