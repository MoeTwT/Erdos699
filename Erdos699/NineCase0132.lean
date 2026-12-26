module

public import Erdos699.NineCase0231
public import Erdos699.NinePoly186
public import Erdos699.NineTailPairs
public import Erdos699.NineCase0132Rows1
public import Erdos699.NineCase0132Rows2
public import Erdos699.NineCase0132Rows3

/-!
# Exclusion of (0,1,3,2) using a degree-186 interpolation polynomial
-/

@[expose] public section
namespace Erdos699.Peaks.Nine.Portfolio
open Slots Fourteen

set_option exponentiation.threshold 1000000000
set_option maxRecDepth 16000
set_option maxHeartbeats 30000000

private def profiles : List Multi.Profile :=
  [⟨P54.m,181,5187⟩, ⟨P99.m,289,9089⟩, ⟨P164.m,462,17878⟩, ⟨P186.m,503,20673⟩]

private def edgesUsed :=
  TailPairs.edges ++ (PairBounds.edges ++ (MoreEdges.edges ++ Multi.baseEdges))

private def highRows : List Joint := [
  Nine.Rows.c0132r1, Nine.Rows.c0132r2, Nine.Rows.c0132r3, Nine.Rows.c0132r4,
  Nine.Rows.c0132r5, Nine.Rows.c0132r6, Nine.Rows.c0132r7, Nine.Rows.c0132r8,
  Nine.Rows.c0132r9, Nine.Rows.c0132r10, Nine.Rows.c0132r11, Nine.Rows.c0132r12,
  Nine.Rows.c0132r13, Nine.Rows.c0132r14, Nine.Rows.c0132r15, Nine.Rows.c0132r16,
  Nine.Rows.c0132r17, Nine.Rows.c0132r18, Nine.Rows.c0132r19, Nine.Rows.c0132r20,
  Nine.Rows.c0132r21, Nine.Rows.c0132r22, Nine.Rows.c0132r23, Nine.Rows.c0132r24,
  Nine.Rows.c0132r25, Nine.Rows.c0132r26, Nine.Rows.c0132r27, Nine.Rows.c0132r28,
  Nine.Rows.c0132r29, Nine.Rows.c0132r30, Nine.Rows.c0132r31, Nine.Rows.c0132r32,
  Nine.Rows.c0132r33, Nine.Rows.c0132r34, Nine.Rows.c0132r35, Nine.Rows.c0132r36,
  Nine.Rows.c0132r37, Nine.Rows.c0132r38, Nine.Rows.c0132r39, Nine.Rows.c0132r40,
  Nine.Rows.c0132r41, Nine.Rows.c0132r42, Nine.Rows.c0132r43, Nine.Rows.c0132r44,
  Nine.Rows.c0132r45]

private theorem highVerified :
    ∀ r ∈ highRows, r.numeric 1000000 475000000 ∧ r.seed.common :=
  List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c0132r1_numeric, Nine.Rows.c0132r1_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c0132r2_numeric, Nine.Rows.c0132r2_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c0132r3_numeric, Nine.Rows.c0132r3_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c0132r4_numeric, Nine.Rows.c0132r4_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c0132r5_numeric, Nine.Rows.c0132r5_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c0132r6_numeric, Nine.Rows.c0132r6_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c0132r7_numeric, Nine.Rows.c0132r7_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c0132r8_numeric, Nine.Rows.c0132r8_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c0132r9_numeric, Nine.Rows.c0132r9_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c0132r10_numeric, Nine.Rows.c0132r10_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c0132r11_numeric, Nine.Rows.c0132r11_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c0132r12_numeric, Nine.Rows.c0132r12_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c0132r13_numeric, Nine.Rows.c0132r13_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c0132r14_numeric, Nine.Rows.c0132r14_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c0132r15_numeric, Nine.Rows.c0132r15_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c0132r16_numeric, Nine.Rows.c0132r16_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c0132r17_numeric, Nine.Rows.c0132r17_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c0132r18_numeric, Nine.Rows.c0132r18_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c0132r19_numeric, Nine.Rows.c0132r19_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c0132r20_numeric, Nine.Rows.c0132r20_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c0132r21_numeric, Nine.Rows.c0132r21_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c0132r22_numeric, Nine.Rows.c0132r22_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c0132r23_numeric, Nine.Rows.c0132r23_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c0132r24_numeric, Nine.Rows.c0132r24_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c0132r25_numeric, Nine.Rows.c0132r25_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c0132r26_numeric, Nine.Rows.c0132r26_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c0132r27_numeric, Nine.Rows.c0132r27_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c0132r28_numeric, Nine.Rows.c0132r28_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c0132r29_numeric, Nine.Rows.c0132r29_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c0132r30_numeric, Nine.Rows.c0132r30_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c0132r31_numeric, Nine.Rows.c0132r31_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c0132r32_numeric, Nine.Rows.c0132r32_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c0132r33_numeric, Nine.Rows.c0132r33_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c0132r34_numeric, Nine.Rows.c0132r34_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c0132r35_numeric, Nine.Rows.c0132r35_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c0132r36_numeric, Nine.Rows.c0132r36_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c0132r37_numeric, Nine.Rows.c0132r37_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c0132r38_numeric, Nine.Rows.c0132r38_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c0132r39_numeric, Nine.Rows.c0132r39_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c0132r40_numeric, Nine.Rows.c0132r40_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c0132r41_numeric, Nine.Rows.c0132r41_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c0132r42_numeric, Nine.Rows.c0132r42_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c0132r43_numeric, Nine.Rows.c0132r43_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c0132r44_numeric, Nine.Rows.c0132r44_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c0132r45_numeric, Nine.Rows.c0132r45_common⟩,
    by simp⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def highCuts := Combine.rowsAt ⟨0,1,3,2⟩ highRows

private theorem highCuts_hold {n : ℕ} {pos : ℕ → ℕ}
    (hn : 2^475000000 ≤ n) (hn9 : 9 ≤ n) (ht : ∀ p, pos p < 9)
    (hd : ∀ p, top n 9 p ∣ n - pos p) (hP : Quad.pack pos = ⟨0,1,3,2⟩) :
    Combine.RowsHold (levels n) highCuts := by
  unfold highCuts
  rw [← hP]
  intro q hq
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
  obtain ⟨hm,ha⟩ := List.mem_filter.mp hr
  obtain ⟨hnumeric,hcommon⟩ := highVerified r hm
  exact Combine.Row.holds_of_joint
    (r.soundAt hn (by decide) hn9 ht hd hnumeric hcommon (Combine.applies_sound ha))

private def rows0132 : List Joint := [Nine.Rows.p9, Nine.Rows.p10, Nine.Rows.v75]

private theorem valid0132 : Multi.Verified rows0132 :=
  List.forall_mem_cons.mpr ⟨⟨Nine.Rows.p9_numeric, Nine.Rows.p9_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.p10_numeric, Nine.Rows.p10_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v75_numeric, Nine.Rows.v75_common⟩,
    by simp⟩⟩⟩

private def tree0132 : Branch.Tree :=
  (.edge 15
   (.edge 45
    (.edge 31 (.edge 177 .leaf .leaf) (.edge 119 (.edge 281 .leaf .leaf) (.edge 74 .leaf (.edge 20 .leaf .leaf))))
    (.edge 325 (.edge 55 .leaf (.edge 25 .leaf (.edge 125 .leaf .leaf))) (.edge 128 .leaf (.edge 24 .leaf .leaf))))
   (.edge 247
    (.edge 31 (.edge 177 (.edge 53 .leaf .leaf) (.edge 25 .leaf .leaf))
     (.edge 119 (.edge 76 .leaf .leaf)
      (.edge 74 (.edge 66 .leaf .leaf) (.edge 20 (.edge 71 .leaf .leaf) (.edge 73 .leaf .leaf)))))
    (.edge 65 (.edge 119 .leaf (.edge 74 (.edge 137 .leaf .leaf) (.edge 73 .leaf .leaf)))
     (.edge 19
      (.edge 3
       (.edge 35
        (.edge 0 .leaf
         (.edge 5 (.edge 26 (.edge 72 .leaf (.combine 3 1 [(138,8),(68,9)])) (.edge 46 .leaf .leaf)) (.edge 2 .leaf (.combine 3 2 [(227,6),(185,7)]))))
        (.edge 0 .leaf
         (.edge 8
          (.edge 2 .leaf (.edge 47 (.combine 3 2 [(227,6),(185,7)]) (.combine 3 2 [(227,10),(185,7)])))
          (.edge 14
           (.edge 2 .leaf
            (.cut 9 ⟨589769,699452,0,672164⟩ .leaf
             (.cut 24 ⟨585992,696405,0,674555⟩ .leaf (.cut 28 ⟨584210,694209,0,675405⟩ .leaf .leaf .leaf .leaf) .leaf
              (.cut 13 ⟨587266,697470,0,672572⟩ .leaf .leaf .leaf (.combine 3 1 [(138,26),(68,13)]))) .leaf
             (.cut 9 ⟨589769,701072,0,668924⟩ .leaf
              (.cut 9 ⟨589769,699992,0,671084⟩ .leaf (.combine 3 1 [(138,26),(68,9)]) .leaf (.combine 3 2 [(227,26),(185,9)])) .leaf
              (.cut 26 ⟨821333,0,700997,0⟩
               (.cut 7 ⟨592980,704284,0,668319⟩ .leaf
                (.cut 40 ⟨820488,0,701186,0⟩ (.cut 42 ⟨819797,0,701340,0⟩ .leaf .leaf (.combine 3 1 [(138,42),(68,44)]) .leaf) .leaf
                 (.cut 39 ⟨820770,703062,0,0⟩
                  (.cut 42 ⟨820360,0,700777,0⟩ (.combine 3 2 [(227,42),(185,44)]) .leaf
                  (.cut 48 ⟨820536,703979,0,0⟩ .leaf (.cut 42 ⟨820486,0,700651,0⟩ .leaf .leaf .leaf .leaf) .leaf .leaf) .leaf) .leaf .leaf .leaf) .leaf) .leaf
                (.cut 40 ⟨820488,0,701186,0⟩ (.combine 3 1 [(138,42),(68,7)]) .leaf
                 (.cut 43 ⟨820592,704149,0,0⟩ (.combine 3 2 [(227,42),(185,7)]) (.combine 3 1 [(138,40),(68,43)]) .leaf .leaf) .leaf)) .leaf
               (.cut 36 ⟨821063,701912,0,0⟩
                (.cut 7 ⟨592980,704284,0,668319⟩ .leaf
                 (.cut 42 ⟨820486,0,700651,0⟩ (.combine 3 2 [(227,42),(185,44)]) .leaf
                  (.cut 43 ⟨820760,703981,0,0⟩ (.cut 48 ⟨820536,703979,0,0⟩ .leaf .leaf .leaf .leaf) (.cut 39 ⟨820770,703062,0,0⟩ .leaf .leaf .leaf .leaf) .leaf .leaf) .leaf) .leaf (.cut 43 ⟨820459,704282,0,0⟩ .leaf .leaf .leaf .leaf)) .leaf .leaf .leaf) .leaf))))
           (.edge 4
            (.edge 9
             (.cut 13 ⟨587266,696583,0,674346⟩ .leaf
              (.cut 25 ⟨585854,695443,0,676463⟩ .leaf
               (.cut 28 ⟨584210,693888,0,676047⟩ .leaf .leaf .leaf (.combine 3 1 [(138,29),(68,28)])) .leaf
               (.cut 26 ⟨822008,0,700322,0⟩ (.combine 3 2 [(227,26),(185,24)]) .leaf
                (.cut 28 ⟨584210,694464,0,674896⟩ .leaf .leaf .leaf
                 (.cut 29 ⟨823290,0,699897,0⟩ (.combine 3 2 [(227,29),(185,24)]) .leaf
                  (.cut 25 ⟨585854,696345,0,674659⟩ .leaf
                  (.cut 45 ⟨823288,0,699629,0⟩ .leaf .leaf
                  (.cut 49 ⟨585792,696264,0,674814⟩ .leaf (.cut 50 ⟨823630,0,699543,0⟩ .leaf .leaf .leaf .leaf) .leaf (.combine 3 2 [(227,29),(185,49)])) .leaf) .leaf (.combine 3 2 [(227,29),(185,24)])) .leaf)) .leaf)) .leaf
              (.cut 13 ⟨587266,697669,0,672174⟩ .leaf (.cut 26 ⟨822008,0,700322,0⟩ .leaf .leaf (.combine 3 2 [(227,29),(185,13)]) .leaf) .leaf
               (.cut 26 ⟨822008,0,700322,0⟩ .leaf .leaf
                (.cut 13 ⟨587266,698097,0,671319⟩ .leaf .leaf .leaf
                 (.cut 29 ⟨823290,0,699897,0⟩
                  (.cut 26 ⟨822364,0,699966,0⟩ .leaf .leaf (.cut 46 ⟨823077,699627,0,0⟩ .leaf .leaf .leaf .leaf) .leaf) .leaf
                  (.cut 36 ⟨823425,699550,0,0⟩ (.cut 46 ⟨823144,699560,0,0⟩ .leaf (.combine 3 1 [(138,45),(68,47)]) .leaf .leaf)
                  (.cut 45 ⟨823288,0,699629,0⟩ .leaf .leaf
                  (.cut 47 ⟨823423,699367,0,0⟩ .leaf (.cut 50 ⟨823630,0,699543,0⟩ .leaf .leaf .leaf .leaf) .leaf .leaf) .leaf) .leaf .leaf) .leaf)) .leaf)))
             (.edge 16
              (.cut 13 ⟨587266,696583,0,674346⟩ .leaf
               (.cut 25 ⟨585854,695443,0,676463⟩ .leaf (.cut 28 ⟨584210,693888,0,676047⟩ .leaf .leaf .leaf .leaf) .leaf (.cut 28 ⟨584210,694464,0,674896⟩ .leaf .leaf .leaf .leaf)) .leaf
               (.cut 13 ⟨587266,697669,0,672174⟩ .leaf .leaf .leaf
                (.cut 13 ⟨587266,698097,0,671319⟩ .leaf .leaf .leaf (.combine 3 1 [(21,31),(185,36)]))))
              (.cut 13 ⟨587266,696419,0,674674⟩ .leaf
               (.cut 25 ⟨585854,695389,0,676571⟩ .leaf
                (.cut 28 ⟨584210,693870,0,676083⟩ .leaf (.combine 3 2 [(227,31),(185,28)]) .leaf (.cut 28 ⟨584210,694376,0,675071⟩ .leaf .leaf .leaf .leaf)) .leaf
                (.cut 28 ⟨584210,694464,0,674896⟩ .leaf .leaf .leaf
                 (.cut 31 ⟨824351,0,698545,0⟩ (.cut 38 ⟨823820,0,698543,0⟩ .leaf .leaf .leaf .leaf) .leaf (.cut 38 ⟨824442,0,697921,0⟩ .leaf .leaf (.combine 3 1 [(138,38),(68,25)]) .leaf) .leaf))) .leaf
               (.cut 13 ⟨587266,697395,0,672722⟩ .leaf
                (.cut 31 ⟨824351,0,698545,0⟩
                 (.cut 30 ⟨586675,696722,0,674000⟩ .leaf (.cut 38 ⟨823820,0,698543,0⟩ .leaf .leaf .leaf .leaf) .leaf (.combine 3 2 [(227,31),(185,30)])) .leaf
                 (.cut 30 ⟨586675,696722,0,674000⟩ .leaf (.cut 38 ⟨824442,0,697921,0⟩ .leaf .leaf (.combine 3 2 [(227,38),(185,41)]) .leaf) .leaf (.combine 3 2 [(227,38),(185,30)])) .leaf) .leaf
                (.cut 13 ⟨587266,698046,0,671420⟩ .leaf (.combine 3 1 [(138,31),(68,13)]) .leaf
                 (.cut 31 ⟨824351,0,698545,0⟩ (.cut 38 ⟨823820,0,698543,0⟩ .leaf .leaf .leaf .leaf) .leaf (.combine 3 1 [(138,38),(68,39)]) .leaf))))))
            (.edge 13 (.edge 9 .leaf (.combine 3 1 [(138,14)])) (.cut 20 ⟨829077,0,693153,0⟩ .leaf .leaf .leaf .leaf)))))))
       (.edge 10
        (.edge 0 .leaf
         (.edge 4
          (.edge 2 .leaf (.edge 14 (.combine 3 2 [(185,7)]) (.edge 16 .leaf (.combine 3 2 [(185,13)]))))
          (.edge 1
           (.cut 17 ⟨833756,684403,0,0⟩ (.cut 23 ⟨832644,690282,0,0⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf) .leaf)))
        (.edge 6
         (.edge 0 .leaf
          (.edge 7
           (.cut 18 ⟨847998,0,0,673534⟩ .leaf .leaf .leaf (.cut 15 ⟨849505,0,684051,0⟩ .leaf .leaf .leaf .leaf)) (.cut 18 ⟨849204,0,0,672328⟩ .leaf .leaf .leaf (.combine 3 1 [(21,19),(185,21)]))))
         (.edge 7 (.cut 15 ⟨849505,0,684051,0⟩ .leaf .leaf .leaf .leaf)
          (.edge 11
           (.edge 12
            (.cut 12 ⟨861602,672228,0,0⟩
             (.cut 21 ⟨856485,673849,0,0⟩ .leaf
              (.cut 27 ⟨860015,672263,0,0⟩
               (.cut 33 ⟨858964,672799,0,0⟩ (.cut 27 ⟨858719,673559,0,0⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf) (.combine 3 1 [(21,32),(185,33)]) .leaf .leaf) .leaf .leaf)
             (.cut 11 ⟨862437,0,673685,0⟩
              (.cut 27 ⟨861243,671035,0,0⟩ (.combine 3 1 [(21,34),(185,35)]) (.cut 33 ⟨861582,670181,0,0⟩ .leaf (.combine 3 1 [(138,37),(68,27)]) .leaf .leaf) .leaf .leaf) .leaf .leaf .leaf) .leaf .leaf) (.cut 11 ⟨865557,0,670565,0⟩ .leaf .leaf (.combine 3 1 [(68,22),(138,11)]) .leaf))
           (.edge 12 (.combine 3 1 [(21,11),(185,12)]) (.cut 11 ⟨869931,0,666191,0⟩ .leaf .leaf (.combine 3 1 [(68,22),(138,11)]) .leaf)))))))
      (.edge 18
       (.edge 12 (.edge 1 .leaf .leaf)
        (.edge 6 .leaf (.edge 11 .leaf (.cut 16 ⟨885449,593491,0,0⟩ .leaf .leaf .leaf .leaf)))) (.edge 78 (.edge 11 .leaf .leaf) .leaf))))))

private theorem checked0132 :
    Branch.checkWith profiles rows0132 ⟨0,1,3,2⟩ edgesUsed highCuts tree0132 = true := by
  decide +kernel

def remaining1 : List Quad := [
  ⟨0,3,1,2⟩]

theorem remaining1_length : remaining1.length = 1 := by decide +kernel

theorem remaining1_nodup : remaining1.Nodup := by decide +kernel

theorem remaining1_subset {q : Quad} (hq : q ∈ remaining1) : q ∈ remaining2 := by
  have h : ∀ p ∈ remaining1, p ∈ remaining2 := by decide +kernel
  exact h q hq

theorem mem_remaining1 {n j : ℕ} (hij : 9 < j) (hj : j ≤ n/2) {pos : ℕ → ℕ}
    (ht : ∀ p, pos p < 9) (hd : ∀ p, top n 9 p ∣ n-pos p)
    (hbad : ¬∃ q : ℕ, q.Prime ∧ 9 ≤ q ∧ q ∣ Nat.gcd (n.choose 9) (n.choose j))
    (hr : NineRestrictions n) : Quad.pack pos ∈ remaining1 := by
  have hn14 : 14 ≤ n := by omega
  have hn9 : 9 ≤ n := le_trans (by decide) hn14
  have hfs : ∀ f ∈ profiles, f.bound n pos :=
    List.forall_mem_cons.mpr ⟨P54.bound hij hj ht hd hbad,
      List.forall_mem_cons.mpr ⟨P99.bound hij hj ht hd hbad,
        List.forall_mem_cons.mpr ⟨P164.bound hij hj ht hd hbad,
          List.forall_mem_cons.mpr ⟨P186.bound hij hj ht hd hbad, by simp⟩⟩⟩⟩
  have he : Holds n edgesUsed :=
    holds_append (TailPairs.verified (nine_large_height hij hj hbad) hn14) <|
      holds_append (PairBounds.verified hr.1 hn14) <|
        holds_append (MoreEdges.verified hr.1 hn14) (Multi.baseEdges_hold hr.1 hn14)
  have hc : ∀ p ∈ remaining2,
      p ≠ ⟨0,1,3,2⟩ →
      p ∈ remaining1 := by decide +kernel
  apply hc _ (mem_remaining2 hij hj ht hd hbad hr)
  intro hP
  have ha := highCuts_hold (nine_large_height hij hj hbad) hn9 ht hd hP
  exact Branch.excludeWith hn14 ht hd hr hfs valid0132 he ha checked0132 hP

end Erdos699.Peaks.Nine.Portfolio
