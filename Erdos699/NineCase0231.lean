module

public import Erdos699.NineLargeHeight
public import Erdos699.NineCase0231Rows1
public import Erdos699.NineCase0231Rows2
public import Erdos699.NineCase0231Rows3

/-!
# Exclusion of (0,2,3,1) using the increased height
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

private def highRows : List Joint := [
  Nine.Rows.c0231r1, Nine.Rows.c0231r2, Nine.Rows.c0231r3, Nine.Rows.c0231r4,
  Nine.Rows.c0231r5, Nine.Rows.c0231r6, Nine.Rows.c0231r7, Nine.Rows.c0231r8,
  Nine.Rows.c0231r9, Nine.Rows.c0231r10, Nine.Rows.c0231r11, Nine.Rows.c0231r12,
  Nine.Rows.c0231r13, Nine.Rows.c0231r14, Nine.Rows.c0231r15, Nine.Rows.c0231r16,
  Nine.Rows.c0231r17, Nine.Rows.c0231r18, Nine.Rows.c0231r19, Nine.Rows.c0231r20,
  Nine.Rows.c0231r21, Nine.Rows.c0231r22, Nine.Rows.c0231r23, Nine.Rows.c0231r24,
  Nine.Rows.c0231r25, Nine.Rows.c0231r26, Nine.Rows.c0231r27, Nine.Rows.c0231r28,
  Nine.Rows.c0231r29, Nine.Rows.c0231r30, Nine.Rows.c0231r31, Nine.Rows.c0231r32,
  Nine.Rows.c0231r33, Nine.Rows.c0231r34, Nine.Rows.c0231r35, Nine.Rows.c0231r36,
  Nine.Rows.c0231r37, Nine.Rows.c0231r38, Nine.Rows.c0231r39, Nine.Rows.c0231r40,
  Nine.Rows.c0231r41, Nine.Rows.c0231r42, Nine.Rows.c0231r43, Nine.Rows.c0231r44,
  Nine.Rows.c0231r45, Nine.Rows.c0231r46, Nine.Rows.c0231r47, Nine.Rows.c0231r48,
  Nine.Rows.c0231r49, Nine.Rows.c0231r50, Nine.Rows.c0231r51, Nine.Rows.c0231r52,
  Nine.Rows.c0231r53, Nine.Rows.c0231r54, Nine.Rows.c0231r55, Nine.Rows.c0231r56,
  Nine.Rows.c0231r57, Nine.Rows.c0231r58]

private theorem highVerified :
    ∀ r ∈ highRows, r.numeric 1000000 475000000 ∧ r.seed.common :=
  List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c0231r1_numeric, Nine.Rows.c0231r1_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c0231r2_numeric, Nine.Rows.c0231r2_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c0231r3_numeric, Nine.Rows.c0231r3_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c0231r4_numeric, Nine.Rows.c0231r4_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c0231r5_numeric, Nine.Rows.c0231r5_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c0231r6_numeric, Nine.Rows.c0231r6_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c0231r7_numeric, Nine.Rows.c0231r7_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c0231r8_numeric, Nine.Rows.c0231r8_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c0231r9_numeric, Nine.Rows.c0231r9_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c0231r10_numeric, Nine.Rows.c0231r10_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c0231r11_numeric, Nine.Rows.c0231r11_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c0231r12_numeric, Nine.Rows.c0231r12_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c0231r13_numeric, Nine.Rows.c0231r13_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c0231r14_numeric, Nine.Rows.c0231r14_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c0231r15_numeric, Nine.Rows.c0231r15_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c0231r16_numeric, Nine.Rows.c0231r16_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c0231r17_numeric, Nine.Rows.c0231r17_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c0231r18_numeric, Nine.Rows.c0231r18_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c0231r19_numeric, Nine.Rows.c0231r19_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c0231r20_numeric, Nine.Rows.c0231r20_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c0231r21_numeric, Nine.Rows.c0231r21_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c0231r22_numeric, Nine.Rows.c0231r22_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c0231r23_numeric, Nine.Rows.c0231r23_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c0231r24_numeric, Nine.Rows.c0231r24_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c0231r25_numeric, Nine.Rows.c0231r25_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c0231r26_numeric, Nine.Rows.c0231r26_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c0231r27_numeric, Nine.Rows.c0231r27_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c0231r28_numeric, Nine.Rows.c0231r28_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c0231r29_numeric, Nine.Rows.c0231r29_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c0231r30_numeric, Nine.Rows.c0231r30_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c0231r31_numeric, Nine.Rows.c0231r31_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c0231r32_numeric, Nine.Rows.c0231r32_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c0231r33_numeric, Nine.Rows.c0231r33_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c0231r34_numeric, Nine.Rows.c0231r34_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c0231r35_numeric, Nine.Rows.c0231r35_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c0231r36_numeric, Nine.Rows.c0231r36_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c0231r37_numeric, Nine.Rows.c0231r37_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c0231r38_numeric, Nine.Rows.c0231r38_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c0231r39_numeric, Nine.Rows.c0231r39_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c0231r40_numeric, Nine.Rows.c0231r40_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c0231r41_numeric, Nine.Rows.c0231r41_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c0231r42_numeric, Nine.Rows.c0231r42_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c0231r43_numeric, Nine.Rows.c0231r43_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c0231r44_numeric, Nine.Rows.c0231r44_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c0231r45_numeric, Nine.Rows.c0231r45_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c0231r46_numeric, Nine.Rows.c0231r46_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c0231r47_numeric, Nine.Rows.c0231r47_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c0231r48_numeric, Nine.Rows.c0231r48_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c0231r49_numeric, Nine.Rows.c0231r49_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c0231r50_numeric, Nine.Rows.c0231r50_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c0231r51_numeric, Nine.Rows.c0231r51_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c0231r52_numeric, Nine.Rows.c0231r52_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c0231r53_numeric, Nine.Rows.c0231r53_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c0231r54_numeric, Nine.Rows.c0231r54_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c0231r55_numeric, Nine.Rows.c0231r55_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c0231r56_numeric, Nine.Rows.c0231r56_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c0231r57_numeric, Nine.Rows.c0231r57_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c0231r58_numeric, Nine.Rows.c0231r58_common⟩,
    by simp⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def highCuts := Combine.rowsAt ⟨0,2,3,1⟩ highRows

private theorem highCuts_hold {n : ℕ} {pos : ℕ → ℕ}
    (hn : 2^475000000 ≤ n) (hn9 : 9 ≤ n) (ht : ∀ p, pos p < 9)
    (hd : ∀ p, top n 9 p ∣ n - pos p) (hP : Quad.pack pos = ⟨0,2,3,1⟩) :
    Combine.RowsHold (levels n) highCuts := by
  unfold highCuts
  rw [← hP]
  intro q hq
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
  obtain ⟨hm,ha⟩ := List.mem_filter.mp hr
  obtain ⟨hnumeric,hcommon⟩ := highVerified r hm
  exact Combine.Row.holds_of_joint
    (r.soundAt hn (by decide) hn9 ht hd hnumeric hcommon (Combine.applies_sound ha))

private def rows0231 : List Joint := [Nine.Rows.p6, Nine.Rows.p10, Nine.Rows.v4, Nine.Rows.v41, Nine.Rows.v97, Nine.Rows.v98, Nine.Rows.v103]

private theorem valid0231 : Multi.Verified rows0231 :=
  List.forall_mem_cons.mpr ⟨⟨Nine.Rows.p6_numeric, Nine.Rows.p6_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.p10_numeric, Nine.Rows.p10_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v4_numeric, Nine.Rows.v4_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v41_numeric, Nine.Rows.v41_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v97_numeric, Nine.Rows.v97_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v98_numeric, Nine.Rows.v98_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v103_numeric, Nine.Rows.v103_common⟩,
    by simp⟩⟩⟩⟩⟩⟩⟩

private def tree0231 : Branch.Tree :=
  (.edge 103
   (.edge 28
    (.edge 14 (.edge 160 .leaf (.edge 8 .leaf .leaf))
     (.edge 102 (.edge 264 .leaf .leaf) (.edge 57 (.edge 49 .leaf .leaf) (.edge 3 .leaf .leaf))))
    (.edge 308
     (.edge 38
      (.edge 36 (.edge 81 .leaf (.edge 63 .leaf .leaf))
       (.edge 63
        (.edge 162 (.edge 34 .leaf (.edge 33 .leaf (.edge 84 .leaf .leaf)))
         (.edge 31
          (.edge 84
           (.edge 86 (.edge 107 .leaf (.cut 18 ⟨633787,264191,0,787001⟩ .leaf .leaf .leaf .leaf)) (.edge 107 .leaf (.cut 18 ⟨633787,264191,0,787001⟩ .leaf .leaf .leaf .leaf))) (.edge 107 .leaf (.cut 16 ⟨0,794976,351918,838603⟩ .leaf .leaf .leaf .leaf)))
          (.edge 5
           (.edge 13 (.cut 16 ⟨0,795400,351918,837755⟩ .leaf .leaf .leaf .leaf)
            (.edge 45 (.cut 16 ⟨0,796568,351918,835419⟩ .leaf .leaf .leaf .leaf) (.combine 2 4 [(251,15),(253,16),(86,11)])))
           (.edge 84
            (.edge 86 (.cut 16 ⟨0,799893,351918,828769⟩ .leaf .leaf .leaf .leaf) (.cut 16 ⟨0,799612,351918,829331⟩ .leaf .leaf .leaf .leaf)) (.cut 16 ⟨0,798761,351918,831033⟩ .leaf .leaf .leaf .leaf))))) .leaf))
      (.edge 8
       (.edge 94
        (.edge 63
         (.edge 5
          (.edge 160
           (.edge 46 (.cut 16 ⟨0,799279,351918,829997⟩ .leaf .leaf .leaf .leaf) (.cut 11 ⟨622687,246733,0,822829⟩ .leaf .leaf .leaf .leaf)) .leaf) (.edge 84 .leaf (.combine 2 3 [(127,10),(190,11)]))) .leaf)
        (.edge 63
         (.edge 5
          (.edge 40
           (.edge 42
            (.edge 43
             (.edge 11 (.edge 232 .leaf (.combine 2 3 [(127,17),(190,18)])) (.edge 232 .leaf (.combine 2 3 [(127,17),(190,18)]))) (.edge 232 .leaf (.combine 2 3 [(127,17),(190,18)])))
            (.edge 16 (.edge 232 .leaf (.combine 2 3 [(127,17),(190,18)])) (.edge 232 .leaf (.combine 2 3 [(127,17),(190,18)]))))
           (.edge 52
            (.edge 15 (.edge 232 .leaf (.combine 2 3 [(127,17),(190,18)])) (.edge 232 .leaf (.combine 2 3 [(127,17),(190,18)]))) (.edge 232 .leaf (.combine 2 3 [(127,17),(190,18)])))) .leaf) .leaf)) (.edge 108 (.edge 63 .leaf .leaf) (.edge 11 .leaf .leaf))))
     (.edge 111
      (.edge 81 (.edge 100 .leaf (.edge 4 (.edge 36 .leaf .leaf) .leaf))
       (.edge 73
        (.edge 4
         (.edge 34 (.edge 10 (.edge 36 .leaf (.edge 33 .leaf .leaf)) .leaf)
          (.edge 10
           (.edge 33 (.cut 3 ⟨0,818570,379937,850046⟩ .leaf .leaf .leaf .leaf) (.edge 107 .leaf .leaf)) .leaf)) (.edge 37 .leaf (.edge 34 .leaf .leaf)))
        (.edge 63
         (.edge 34 (.edge 36 .leaf (.edge 33 .leaf .leaf))
          (.edge 33 (.edge 86 (.edge 101 .leaf .leaf) .leaf)
           (.edge 86
            (.edge 101 (.edge 107 .leaf .leaf)
             (.edge 107 .leaf
              (.edge 106 (.cut 18 ⟨633787,264191,0,787001⟩ .leaf .leaf .leaf .leaf) (.cut 18 ⟨633787,264191,0,787001⟩ .leaf .leaf .leaf .leaf))))
            (.edge 107 (.edge 162 .leaf (.edge 84 .leaf .leaf))
             (.edge 84 (.cut 18 ⟨633787,264191,0,787001⟩ .leaf .leaf .leaf .leaf) (.cut 16 ⟨0,794976,351918,838603⟩ .leaf .leaf .leaf .leaf)))))) .leaf)))
      (.edge 7 (.edge 112 .leaf .leaf)
       (.edge 73
        (.edge 4
         (.edge 34 .leaf
          (.edge 10
           (.edge 33 (.cut 3 ⟨0,818570,379937,850046⟩ .leaf .leaf .leaf .leaf) (.edge 107 .leaf .leaf)) .leaf)) (.edge 37 .leaf (.edge 34 .leaf .leaf)))
        (.edge 63
         (.edge 34 .leaf
          (.edge 33 (.edge 86 (.edge 101 .leaf .leaf) .leaf)
           (.edge 86
            (.edge 101 (.edge 107 .leaf .leaf)
             (.edge 107 .leaf
              (.edge 106 (.cut 18 ⟨633787,264191,0,787001⟩ .leaf .leaf .leaf .leaf) (.cut 18 ⟨633787,264191,0,787001⟩ .leaf .leaf .leaf .leaf))))
            (.edge 107 (.edge 162 .leaf (.edge 84 .leaf .leaf))
             (.edge 84 (.cut 18 ⟨633787,264191,0,787001⟩ .leaf .leaf .leaf .leaf) (.cut 16 ⟨0,794976,351918,838603⟩ .leaf .leaf .leaf .leaf)))))) .leaf))))))
   (.edge 230
    (.edge 14
     (.edge 160 (.edge 36 .leaf .leaf) (.edge 8 .leaf (.edge 97 .leaf (.edge 29 .leaf .leaf))))
     (.edge 310 (.edge 59 .leaf .leaf)
      (.edge 57 (.edge 49 .leaf .leaf)
       (.edge 56 (.edge 3 .leaf .leaf) (.edge 237 (.edge 9 .leaf .leaf) (.edge 54 .leaf .leaf))))))
    (.edge 48
     (.edge 310 (.edge 59 .leaf .leaf)
      (.edge 57 (.edge 120 .leaf .leaf) (.edge 56 (.edge 51 .leaf .leaf) (.edge 54 .leaf .leaf))))
     (.edge 2
      (.edge 22
       (.edge 30
        (.edge 126 .leaf
         (.edge 9
          (.edge 290 (.edge 55 .leaf (.combine 2 1 [(64,12),(126,13)]))
           (.edge 18 (.cut 13 ⟨792712,0,724950,0⟩ .leaf .leaf .leaf .leaf) (.combine 2 1 [(169,12),(21,14)])))
          (.edge 28
           (.edge 18
            (.edge 29 (.cut 13 ⟨794377,0,723285,0⟩ .leaf .leaf (.combine 2 1 [(169,12),(21,14)]) .leaf)
             (.cut 12 ⟨750184,0,0,677539⟩ .leaf .leaf .leaf (.cut 13 ⟨796024,0,721638,0⟩ .leaf .leaf .leaf .leaf)))
            (.cut 12 ⟨750184,0,0,677539⟩ .leaf .leaf .leaf
             (.cut 14 ⟨803805,0,713207,0⟩ (.cut 46 ⟨803070,0,713779,0⟩ .leaf .leaf .leaf .leaf) .leaf (.cut 14 ⟨804056,0,712956,0⟩ .leaf .leaf .leaf .leaf) .leaf)))
           (.edge 18
            (.cut 12 ⟨750184,0,0,677539⟩ .leaf .leaf .leaf
             (.cut 42 ⟨707326,710139,0,0⟩ .leaf (.cut 14 ⟨797000,0,720012,0⟩ .leaf .leaf .leaf .leaf) .leaf .leaf))
            (.cut 12 ⟨750184,0,0,677539⟩ .leaf .leaf .leaf
             (.cut 42 ⟨707326,710139,0,0⟩ .leaf (.cut 14 ⟨803805,0,713207,0⟩ .leaf .leaf .leaf .leaf) .leaf .leaf))))))
        (.edge 126 .leaf
         (.edge 26
          (.cut 19 ⟨813901,0,706855,0⟩
           (.cut 12 ⟨750184,0,0,677539⟩ .leaf .leaf .leaf
            (.cut 42 ⟨707326,710139,0,0⟩ .leaf
             (.cut 40 ⟨810287,0,709452,0⟩
              (.cut 57 ⟨808358,0,711138,0⟩
               (.cut 61 ⟨807198,0,711136,0⟩ (.cut 57 ⟨806814,0,712682,0⟩ .leaf .leaf .leaf .leaf) .leaf (.cut 64 ⟨807623,0,709566,0⟩ .leaf .leaf .leaf .leaf) .leaf) .leaf
               (.cut 62 ⟨808707,0,709558,0⟩ (.cut 64 ⟨807623,0,709566,0⟩ .leaf .leaf .leaf .leaf) .leaf
                (.cut 65 ⟨808917,0,708188,0⟩ .leaf .leaf (.cut 58 ⟨809568,0,703590,0⟩ .leaf .leaf .leaf .leaf) .leaf) .leaf) .leaf) .leaf
              (.cut 57 ⟨811972,0,707524,0⟩
               (.cut 58 ⟨809568,0,703590,0⟩ (.cut 65 ⟨808610,0,708495,0⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf) .leaf
               (.cut 61 ⟨812079,0,706255,0⟩ (.cut 58 ⟨809568,0,703590,0⟩ .leaf .leaf .leaf .leaf) .leaf
                (.cut 58 ⟨810402,0,702756,0⟩ .leaf .leaf (.cut 58 ⟨811793,0,701365,0⟩ .leaf .leaf .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf .leaf)) .leaf
           (.cut 12 ⟨750184,0,0,677539⟩ .leaf .leaf .leaf
            (.cut 42 ⟨707326,710139,0,0⟩ .leaf
             (.cut 19 ⟨815874,0,704882,0⟩
              (.cut 53 ⟨814323,323630,0,672920⟩
               (.cut 58 ⟨810313,0,702845,0⟩ .leaf .leaf (.cut 58 ⟨811793,0,701365,0⟩ .leaf .leaf .leaf .leaf) .leaf) .leaf .leaf (.cut 40 ⟨814281,0,705458,0⟩ .leaf .leaf .leaf .leaf)) .leaf
              (.cut 58 ⟨811793,0,701365,0⟩ .leaf .leaf
               (.cut 53 ⟨815102,323630,0,672530⟩ (.cut 53 ⟨814323,323630,0,672920⟩ .leaf .leaf .leaf .leaf) .leaf .leaf
                (.cut 53 ⟨816750,323630,0,671706⟩ .leaf .leaf .leaf (.cut 21 ⟨819560,328199,0,667444⟩ .leaf .leaf .leaf .leaf))) .leaf) .leaf) .leaf .leaf)) .leaf)
          (.edge 20
           (.cut 21 ⟨819560,328199,0,667444⟩
            (.cut 12 ⟨750184,0,0,677539⟩ .leaf .leaf .leaf
             (.cut 42 ⟨707326,710139,0,0⟩ .leaf
              (.cut 53 ⟨814734,323630,0,672714⟩
               (.cut 58 ⟨811491,0,701667,0⟩ .leaf .leaf (.cut 53 ⟨814323,323630,0,672920⟩ .leaf .leaf .leaf .leaf) .leaf) .leaf .leaf
               (.cut 58 ⟨811793,0,701365,0⟩ .leaf .leaf (.cut 53 ⟨816750,323630,0,671706⟩ .leaf .leaf .leaf .leaf) .leaf)) .leaf .leaf)) .leaf .leaf
            (.cut 42 ⟨707326,710139,0,0⟩ .leaf
             (.cut 41 ⟨824928,328199,0,664759⟩
              (.cut 54 ⟨823095,327933,0,665613⟩
               (.cut 54 ⟨821873,327933,0,666224⟩ (.cut 54 ⟨821059,327933,0,666631⟩ .leaf .leaf .leaf .leaf) .leaf .leaf (.cut 58 ⟨811793,0,701365,0⟩ .leaf .leaf .leaf .leaf)) .leaf .leaf (.cut 58 ⟨811793,0,701365,0⟩ .leaf .leaf .leaf .leaf)) .leaf .leaf
              (.cut 23 ⟨825963,708489,0,0⟩ (.cut 58 ⟨811793,0,701365,0⟩ .leaf .leaf .leaf .leaf)
               (.cut 50 ⟨826478,707354,0,0⟩
                (.cut 58 ⟨811793,0,701365,0⟩ .leaf .leaf (.cut 66 ⟨825848,327483,0,664131⟩ .leaf .leaf .leaf .leaf) .leaf)
                (.cut 58 ⟨811793,0,701365,0⟩ .leaf .leaf
                 (.cut 63 ⟨826521,706262,0,0⟩ (.cut 66 ⟨825878,327483,0,664116⟩ .leaf .leaf .leaf .leaf)
                  (.cut 67 ⟨826518,327500,0,663800⟩ (.cut 66 ⟨825876,327483,0,664117⟩ .leaf .leaf .leaf .leaf) .leaf .leaf
                  (.cut 55 ⟨826934,705584,0,0⟩ .leaf (.cut 52 ⟨826937,704507,0,0⟩ .leaf .leaf .leaf .leaf) .leaf .leaf)) .leaf .leaf) .leaf) .leaf .leaf) .leaf .leaf)) .leaf .leaf))
           (.edge 24
            (.cut 24 ⟨826160,709615,0,0⟩
             (.cut 21 ⟨819560,328199,0,667444⟩
              (.cut 12 ⟨750184,0,0,677539⟩ .leaf .leaf .leaf
               (.cut 42 ⟨707326,710139,0,0⟩ .leaf (.cut 53 ⟨814734,323630,0,672714⟩ .leaf .leaf .leaf .leaf) .leaf .leaf)) .leaf .leaf
              (.cut 42 ⟨707326,710139,0,0⟩ .leaf (.cut 54 ⟨823917,327933,0,665202⟩ .leaf .leaf .leaf .leaf) .leaf .leaf))
             (.cut 12 ⟨750184,0,0,677539⟩ .leaf .leaf .leaf
              (.cut 49 ⟨828147,705149,0,0⟩
               (.cut 21 ⟨819560,328199,0,667444⟩ (.cut 53 ⟨814734,323630,0,672714⟩ .leaf .leaf .leaf .leaf) .leaf .leaf
                (.cut 54 ⟨825241,327933,0,664540⟩ (.cut 54 ⟨823305,327933,0,665508⟩ .leaf .leaf .leaf .leaf) .leaf .leaf
                 (.cut 23 ⟨826492,707960,0,0⟩ .leaf
                  (.cut 49 ⟨826741,706555,0,0⟩ .leaf (.cut 52 ⟨826937,704507,0,0⟩ .leaf .leaf .leaf .leaf) .leaf .leaf) .leaf .leaf)))
               (.cut 52 ⟨829454,701990,0,0⟩
                (.cut 21 ⟨819560,328199,0,667444⟩ .leaf .leaf .leaf (.cut 54 ⟨826113,327933,0,664104⟩ .leaf .leaf .leaf .leaf))
                (.cut 21 ⟨821531,328199,0,666458⟩ .leaf .leaf .leaf (.cut 21 ⟨828283,328199,0,663082⟩ .leaf .leaf .leaf .leaf)) .leaf .leaf) .leaf .leaf)) .leaf .leaf)
            (.cut 12 ⟨750184,0,0,677539⟩ .leaf .leaf .leaf
             (.cut 23 ⟨830098,704354,0,0⟩
              (.cut 21 ⟨819855,328199,0,667296⟩ (.cut 53 ⟨814930,323630,0,672616⟩ .leaf .leaf .leaf .leaf) .leaf .leaf
               (.cut 54 ⟨826641,327933,0,663840⟩ (.cut 54 ⟨824337,327933,0,664992⟩ .leaf .leaf .leaf .leaf) .leaf .leaf
                (.cut 49 ⟨827012,706284,0,0⟩ .leaf (.cut 52 ⟨827629,703815,0,0⟩ .leaf .leaf .leaf .leaf) .leaf .leaf)))
              (.cut 25 ⟨831867,351058,0,663265⟩
               (.cut 52 ⟨829478,701966,0,0⟩
                (.cut 21 ⟨819560,328199,0,667444⟩ .leaf .leaf .leaf (.combine 2 2 [(127,52),(169,21)]))
                (.cut 21 ⟨821033,328199,0,666707⟩ .leaf .leaf .leaf (.combine 2 2 [(84,59),(127,60),(169,21)])) .leaf .leaf) .leaf .leaf
               (.cut 52 ⟨831101,700343,0,0⟩ .leaf (.cut 52 ⟨833107,698337,0,0⟩ .leaf (.combine 2 2 [(127,55),(169,25)]) .leaf .leaf) .leaf .leaf)) .leaf .leaf)))))))
       (.edge 17
        (.edge 126 .leaf
         (.edge 21
          (.edge 32
           (.edge 24
            (.cut 24 ⟨826160,709615,0,0⟩
             (.cut 21 ⟨819560,328199,0,667444⟩
              (.cut 12 ⟨750184,0,0,677539⟩ .leaf .leaf .leaf
               (.cut 42 ⟨707326,710139,0,0⟩ .leaf (.cut 53 ⟨814734,323630,0,672714⟩ .leaf .leaf .leaf .leaf) .leaf .leaf)) .leaf .leaf (.cut 42 ⟨707326,710139,0,0⟩ .leaf .leaf .leaf .leaf))
             (.cut 12 ⟨750184,0,0,677539⟩ .leaf .leaf .leaf
              (.cut 49 ⟨828147,705149,0,0⟩
               (.cut 21 ⟨819560,328199,0,667444⟩ (.cut 53 ⟨814734,323630,0,672714⟩ .leaf .leaf .leaf .leaf) .leaf .leaf (.cut 54 ⟨825241,327933,0,664540⟩ .leaf .leaf .leaf .leaf))
               (.cut 52 ⟨829454,701990,0,0⟩ (.cut 21 ⟨819560,328199,0,667444⟩ .leaf .leaf .leaf .leaf)
                (.cut 21 ⟨821531,328199,0,666458⟩ .leaf .leaf .leaf (.combine 2 2 [(127,52),(169,21)])) .leaf .leaf) .leaf .leaf)) .leaf .leaf)
            (.cut 12 ⟨750184,0,0,677539⟩ .leaf .leaf .leaf
             (.cut 23 ⟨830098,704354,0,0⟩
              (.cut 21 ⟨819855,328199,0,667296⟩ (.cut 53 ⟨814930,323630,0,672616⟩ .leaf .leaf .leaf .leaf) .leaf .leaf
               (.cut 54 ⟨826641,327933,0,663840⟩ (.cut 54 ⟨824337,327933,0,664992⟩ .leaf .leaf .leaf .leaf) .leaf .leaf (.cut 49 ⟨827012,706284,0,0⟩ .leaf .leaf .leaf .leaf)))
              (.cut 25 ⟨831867,351058,0,663265⟩
               (.cut 52 ⟨829478,701966,0,0⟩ (.cut 21 ⟨819560,328199,0,667444⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf) .leaf .leaf .leaf) .leaf .leaf)))
           (.edge 19
            (.cut 12 ⟨750184,0,0,677539⟩ .leaf .leaf .leaf
             (.cut 23 ⟨831784,702668,0,0⟩
              (.cut 49 ⟨828292,705004,0,0⟩
               (.cut 21 ⟨819560,328199,0,667444⟩ .leaf .leaf .leaf (.cut 54 ⟨825339,327933,0,664491⟩ .leaf .leaf .leaf .leaf))
               (.cut 52 ⟨829112,702332,0,0⟩ (.cut 21 ⟨819560,328199,0,667444⟩ .leaf .leaf .leaf .leaf) (.cut 21 ⟨820979,328199,0,666734⟩ .leaf .leaf .leaf .leaf) .leaf .leaf) .leaf .leaf)
              (.cut 25 ⟨831867,351058,0,663265⟩ (.cut 21 ⟨821033,328199,0,666707⟩ .leaf .leaf .leaf .leaf) .leaf .leaf (.cut 52 ⟨833194,698250,0,0⟩ .leaf .leaf .leaf .leaf)) .leaf .leaf))
            (.cut 25 ⟨831867,351058,0,663265⟩
             (.cut 12 ⟨750184,0,0,677539⟩ .leaf .leaf .leaf
              (.cut 49 ⟨828770,704526,0,0⟩
               (.cut 21 ⟨819560,328199,0,667444⟩ .leaf .leaf .leaf (.combine 2 2 [(127,48),(169,21)]))
               (.cut 52 ⟨829392,702052,0,0⟩ (.cut 21 ⟨819560,328199,0,667444⟩ .leaf .leaf .leaf .leaf) (.cut 21 ⟨821033,328199,0,666707⟩ .leaf .leaf .leaf .leaf) .leaf .leaf) .leaf .leaf)) .leaf .leaf
             (.cut 23 ⟨834721,699731,0,0⟩ (.cut 49 ⟨830197,703099,0,0⟩ .leaf .leaf .leaf .leaf)
              (.cut 34 ⟨838876,350038,0,659530⟩
               (.cut 39 ⟨836424,350299,0,660815⟩ (.combine 2 2 [(127,49),(169,25)]) .leaf .leaf .leaf) .leaf .leaf
               (.cut 24 ⟨839328,696447,0,0⟩ .leaf
                (.cut 56 ⟨841143,348555,0,658062⟩ .leaf .leaf .leaf (.cut 38 ⟨841373,694984,0,0⟩ .leaf .leaf .leaf .leaf)) .leaf .leaf)) .leaf .leaf))))
          (.edge 27
           (.edge 183
            (.cut 25 ⟨831867,351058,0,663265⟩
             (.cut 12 ⟨750184,0,0,677539⟩ .leaf .leaf .leaf
              (.cut 49 ⟨829643,703653,0,0⟩
               (.cut 21 ⟨819560,328199,0,667444⟩ .leaf .leaf .leaf (.combine 2 2 [(127,55),(169,21)]))
               (.cut 21 ⟨821033,328199,0,666707⟩ .leaf .leaf .leaf (.combine 2 2 [(127,52),(169,21)])) .leaf .leaf)) .leaf .leaf
             (.cut 23 ⟨836333,698119,0,0⟩
              (.cut 49 ⟨831876,701420,0,0⟩ .leaf (.cut 52 ⟨833178,698266,0,0⟩ .leaf .leaf .leaf .leaf) .leaf .leaf)
              (.cut 43 ⟨839702,348980,0,658878⟩
               (.cut 39 ⟨836976,350299,0,660539⟩ .leaf .leaf .leaf (.combine 2 2 [(127,51),(169,34)])) .leaf .leaf
               (.cut 33 ⟨841629,695658,0,0⟩ (.cut 24 ⟨839642,696133,0,0⟩ .leaf .leaf .leaf .leaf) (.cut 32 ⟨841793,693146,0,0⟩ .leaf .leaf .leaf .leaf) .leaf .leaf)) .leaf .leaf))
            (.edge 25
             (.cut 25 ⟨831867,351058,0,663265⟩
              (.cut 12 ⟨750184,0,0,677539⟩ .leaf .leaf .leaf
               (.cut 49 ⟨829643,703653,0,0⟩
                (.cut 21 ⟨819560,328199,0,667444⟩ .leaf .leaf .leaf (.combine 2 2 [(127,55),(169,21)]))
                (.cut 21 ⟨821033,328199,0,666707⟩ .leaf .leaf .leaf (.combine 2 2 [(127,52),(169,21)])) .leaf .leaf)) .leaf .leaf
              (.cut 22 ⟨837173,697937,0,0⟩
               (.cut 49 ⟨832296,701000,0,0⟩ .leaf (.cut 55 ⟨834345,698173,0,0⟩ .leaf .leaf .leaf .leaf) .leaf .leaf)
               (.cut 43 ⟨840384,348980,0,658537⟩
                (.cut 34 ⟨837390,350038,0,660273⟩ .leaf .leaf .leaf (.cut 22 ⟨838778,696332,0,0⟩ .leaf .leaf .leaf .leaf)) .leaf .leaf
                (.cut 38 ⟨841766,694591,0,0⟩ (.cut 24 ⟨839802,695973,0,0⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf)) .leaf .leaf))
             (.edge 293
              (.cut 25 ⟨831867,351058,0,663265⟩
               (.cut 12 ⟨750184,0,0,677539⟩ .leaf .leaf .leaf
                (.cut 21 ⟨821033,328199,0,666707⟩ (.cut 21 ⟨819560,328199,0,667444⟩ .leaf .leaf .leaf .leaf) .leaf .leaf (.combine 2 2 [(127,52),(169,21)]))) .leaf .leaf
               (.cut 24 ⟨839178,696597,0,0⟩
                (.cut 49 ⟨833982,699314,0,0⟩ .leaf
                 (.cut 39 ⟨836626,350299,0,660714⟩ (.combine 2 2 [(127,49),(169,25)]) .leaf .leaf .leaf) .leaf .leaf)
                (.cut 43 ⟨841702,348980,0,657878⟩
                 (.cut 34 ⟨838270,350038,0,659833⟩ .leaf .leaf .leaf
                  (.cut 29 ⟨840361,348736,0,658493⟩ .leaf .leaf .leaf (.cut 24 ⟨840218,695557,0,0⟩ .leaf .leaf .leaf .leaf))) .leaf .leaf (.cut 32 ⟨842716,692223,0,0⟩ .leaf .leaf .leaf .leaf)) .leaf .leaf))
              (.edge 170
               (.cut 25 ⟨831867,351058,0,663265⟩
                (.cut 12 ⟨750184,0,0,677539⟩ .leaf .leaf .leaf
                 (.cut 21 ⟨821033,328199,0,666707⟩ (.cut 21 ⟨819560,328199,0,667444⟩ .leaf .leaf .leaf .leaf) .leaf .leaf (.combine 2 2 [(127,52),(169,21)]))) .leaf .leaf
                (.cut 24 ⟨839178,696597,0,0⟩
                 (.cut 49 ⟨833982,699314,0,0⟩ .leaf
                  (.cut 39 ⟨836626,350299,0,660714⟩ (.combine 2 2 [(127,49),(169,25)]) .leaf .leaf .leaf) .leaf .leaf)
                 (.cut 43 ⟨841702,348980,0,657878⟩
                  (.cut 34 ⟨838270,350038,0,659833⟩ .leaf .leaf .leaf
                  (.cut 29 ⟨840361,348736,0,658493⟩ .leaf .leaf .leaf (.cut 24 ⟨840218,695557,0,0⟩ .leaf .leaf .leaf .leaf))) .leaf .leaf (.cut 32 ⟨842716,692223,0,0⟩ .leaf .leaf .leaf .leaf)) .leaf .leaf))
               (.cut 25 ⟨831867,351058,0,663265⟩
                (.cut 12 ⟨750184,0,0,677539⟩ .leaf .leaf .leaf
                 (.cut 21 ⟨821033,328199,0,666707⟩ (.cut 21 ⟨819560,328199,0,667444⟩ .leaf .leaf .leaf .leaf) .leaf .leaf (.combine 2 2 [(127,52),(169,21)]))) .leaf .leaf
                (.cut 24 ⟨839439,696336,0,0⟩
                 (.cut 49 ⟨834113,699183,0,0⟩ .leaf (.cut 39 ⟨836800,350299,0,660627⟩ .leaf .leaf .leaf .leaf) .leaf .leaf)
                 (.cut 43 ⟨842050,348980,0,657704⟩
                  (.cut 34 ⟨838502,350038,0,659717⟩ .leaf .leaf .leaf (.combine 2 2 [(127,33),(169,34)])) .leaf .leaf .leaf) .leaf .leaf))))))
           (.edge 293
            (.edge 183 (.cut 25 ⟨831867,351058,0,663265⟩ .leaf .leaf .leaf .leaf)
             (.cut 25 ⟨831867,351058,0,663265⟩ .leaf .leaf .leaf (.combine 2 2 [(84,31),(127,32),(169,25)])))
            (.edge 203
             (.edge 170
              (.cut 25 ⟨831867,351058,0,663265⟩ .leaf .leaf .leaf (.combine 2 2 [(84,31),(127,32),(169,25)]))
              (.cut 25 ⟨831867,351058,0,663265⟩ .leaf .leaf .leaf (.combine 2 2 [(84,7),(127,32),(169,25)])))
             (.edge 127
              (.cut 25 ⟨832496,351058,0,662950⟩ .leaf .leaf .leaf (.combine 2 2 [(84,9),(127,32),(169,25)]))
              (.cut 25 ⟨834732,351058,0,661832⟩ .leaf .leaf .leaf (.combine 2 2 [(84,37),(127,38),(169,39)]))))))))
        (.edge 127
         (.edge 126 .leaf
          (.edge 293
           (.edge 183 (.cut 25 ⟨831867,351058,0,663265⟩ .leaf .leaf .leaf .leaf) (.cut 25 ⟨831867,351058,0,663265⟩ .leaf .leaf .leaf .leaf))
           (.edge 203
            (.edge 170 (.cut 25 ⟨831867,351058,0,663265⟩ .leaf .leaf .leaf .leaf) (.cut 25 ⟨831867,351058,0,663265⟩ .leaf .leaf .leaf .leaf)) (.cut 25 ⟨832496,351058,0,662950⟩ .leaf .leaf .leaf .leaf))))
         (.edge 137
          (.edge 173
           (.edge 227
            (.edge 203
             (.edge 170 (.cut 25 ⟨831867,351058,0,663265⟩ .leaf .leaf .leaf .leaf) (.cut 25 ⟨832384,351058,0,663006⟩ .leaf .leaf .leaf .leaf))
             (.cut 25 ⟨835718,351058,0,661339⟩ .leaf .leaf .leaf (.combine 2 2 [(84,8),(127,33),(169,34)])))
            (.cut 25 ⟨839718,351058,0,659339⟩ .leaf .leaf .leaf
             (.cut 35 ⟨852655,346771,0,651903⟩ .leaf .leaf .leaf (.combine 2 2 [(84,26),(127,44),(169,45)]))))
           (.edge 41
            (.cut 25 ⟨844732,351058,0,656832⟩ .leaf .leaf .leaf
             (.cut 36 ⟨859338,346754,0,648558⟩ (.combine 2 2 [(84,26),(127,33),(169,28)]) .leaf .leaf (.combine 2 1 [(126,26),(64,36)])))
            (.cut 25 ⟨845052,351058,0,656672⟩ .leaf .leaf .leaf (.combine 2 2 [(211,26),(169,27)]))))
          (.edge 39
           (.edge 41
            (.cut 25 ⟨844732,351058,0,656832⟩ .leaf .leaf .leaf (.combine 2 2 [(211,26),(169,28)]))
            (.edge 0
             (.cut 25 ⟨848066,351058,0,655165⟩ .leaf .leaf .leaf (.combine 2 2 [(211,26),(169,35)]))
             (.cut 25 ⟨849732,351058,0,654332⟩ .leaf .leaf .leaf (.combine 2 2 [(211,26),(169,36)]))))
           (.edge 23
            (.cut 25 ⟨853066,351058,0,652665⟩ .leaf .leaf .leaf (.combine 2 2 [(211,26),(169,29)]))
            (.cut 25 ⟨856400,351058,0,650998⟩ .leaf .leaf .leaf (.combine 2 2 [(211,26),(169,30)]))))))))
      (.edge 1
       (.edge 41
        (.edge 293 (.edge 126 .leaf (.edge 19 .leaf .leaf)) (.edge 27 (.edge 19 .leaf .leaf) .leaf))
        (.edge 127 .leaf (.edge 23 .leaf (.cut 20 ⟨884550,383747,0,661648⟩ .leaf .leaf .leaf .leaf)))) (.edge 61 .leaf .leaf))))))

private theorem checked0231 :
    Branch.checkWith profiles rows0231 ⟨0,2,3,1⟩ edgesUsed highCuts tree0231 = true := by
  decide +kernel

def remaining2 : List Quad := [
  ⟨0,1,3,2⟩, ⟨0,3,1,2⟩]

theorem remaining2_length : remaining2.length = 2 := by decide +kernel

theorem remaining2_nodup : remaining2.Nodup := by decide +kernel

theorem remaining2_subset {q : Quad} (hq : q ∈ remaining2) : q ∈ remaining3 := by
  have h : ∀ p ∈ remaining2, p ∈ remaining3 := by decide +kernel
  exact h q hq

theorem mem_remaining2 {n j : ℕ} (hij : 9 < j) (hj : j ≤ n/2) {pos : ℕ → ℕ}
    (ht : ∀ p, pos p < 9) (hd : ∀ p, top n 9 p ∣ n-pos p)
    (hbad : ¬∃ q : ℕ, q.Prime ∧ 9 ≤ q ∧ q ∣ Nat.gcd (n.choose 9) (n.choose j))
    (hr : NineRestrictions n) : Quad.pack pos ∈ remaining2 := by
  have hn14 : 14 ≤ n := by omega
  have hn9 : 9 ≤ n := le_trans (by decide) hn14
  have hfs : ∀ f ∈ profiles, f.bound n pos :=
    List.forall_mem_cons.mpr ⟨P54.bound hij hj ht hd hbad,
      List.forall_mem_cons.mpr ⟨P99.bound hij hj ht hd hbad,
        List.forall_mem_cons.mpr ⟨P164.bound hij hj ht hd hbad, by simp⟩⟩⟩
  have he : Holds n edgesUsed :=
    holds_append (PairBounds.verified hr.1 hn14) <|
      holds_append (MoreEdges.verified hr.1 hn14) (Multi.baseEdges_hold hr.1 hn14)
  have hc : ∀ p ∈ remaining3,
      p ≠ ⟨0,2,3,1⟩ →
      p ∈ remaining2 := by decide +kernel
  apply hc _ (mem_remaining3 hij hj ht hd hbad hr)
  intro hP
  have ha := highCuts_hold (nine_large_height hij hj hbad) hn9 ht hd hP
  exact Branch.excludeWith hn14 ht hd hr hfs valid0231 he ha checked0231 hP

end Erdos699.Peaks.Nine.Portfolio
