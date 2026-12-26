module

public import Erdos699.NineCase0132
public import Erdos699.NinePoly186
public import Erdos699.NineFinalPairs
public import Erdos699.NineCase0312Rows1
public import Erdos699.NineCase0312Rows2
public import Erdos699.NineCase0312Rows3

/-!
# Exclusion of (0,3,1,2) using a degree-186 interpolation polynomial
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
  FinalPairs.edges ++ (PairBounds.edges ++ (MoreEdges.edges ++ Multi.baseEdges))

private def highRows : List Joint := [
  Nine.Rows.c0312r1, Nine.Rows.c0312r2, Nine.Rows.c0312r3, Nine.Rows.c0312r4,
  Nine.Rows.c0312r5, Nine.Rows.c0312r6, Nine.Rows.c0312r7, Nine.Rows.c0312r8,
  Nine.Rows.c0312r9, Nine.Rows.c0312r10, Nine.Rows.c0312r11, Nine.Rows.c0312r12,
  Nine.Rows.c0312r13, Nine.Rows.c0312r14, Nine.Rows.c0312r15, Nine.Rows.c0312r16,
  Nine.Rows.c0312r17, Nine.Rows.c0312r18, Nine.Rows.c0312r19, Nine.Rows.c0312r20,
  Nine.Rows.c0312r21, Nine.Rows.c0312r22, Nine.Rows.c0312r23, Nine.Rows.c0312r24,
  Nine.Rows.c0312r25, Nine.Rows.c0312r26, Nine.Rows.c0312r27, Nine.Rows.c0312r28,
  Nine.Rows.c0312r29, Nine.Rows.c0312r30, Nine.Rows.c0312r31, Nine.Rows.c0312r32,
  Nine.Rows.c0312r33, Nine.Rows.c0312r34, Nine.Rows.c0312r35, Nine.Rows.c0312r36,
  Nine.Rows.c0312r37, Nine.Rows.c0312r38, Nine.Rows.c0312r39, Nine.Rows.c0312r40,
  Nine.Rows.c0312r41, Nine.Rows.c0312r42, Nine.Rows.c0312r43]

private theorem highVerified :
    ∀ r ∈ highRows, r.numeric 1000000 475000000 ∧ r.seed.common :=
  List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c0312r1_numeric, Nine.Rows.c0312r1_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c0312r2_numeric, Nine.Rows.c0312r2_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c0312r3_numeric, Nine.Rows.c0312r3_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c0312r4_numeric, Nine.Rows.c0312r4_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c0312r5_numeric, Nine.Rows.c0312r5_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c0312r6_numeric, Nine.Rows.c0312r6_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c0312r7_numeric, Nine.Rows.c0312r7_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c0312r8_numeric, Nine.Rows.c0312r8_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c0312r9_numeric, Nine.Rows.c0312r9_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c0312r10_numeric, Nine.Rows.c0312r10_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c0312r11_numeric, Nine.Rows.c0312r11_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c0312r12_numeric, Nine.Rows.c0312r12_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c0312r13_numeric, Nine.Rows.c0312r13_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c0312r14_numeric, Nine.Rows.c0312r14_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c0312r15_numeric, Nine.Rows.c0312r15_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c0312r16_numeric, Nine.Rows.c0312r16_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c0312r17_numeric, Nine.Rows.c0312r17_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c0312r18_numeric, Nine.Rows.c0312r18_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c0312r19_numeric, Nine.Rows.c0312r19_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c0312r20_numeric, Nine.Rows.c0312r20_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c0312r21_numeric, Nine.Rows.c0312r21_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c0312r22_numeric, Nine.Rows.c0312r22_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c0312r23_numeric, Nine.Rows.c0312r23_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c0312r24_numeric, Nine.Rows.c0312r24_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c0312r25_numeric, Nine.Rows.c0312r25_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c0312r26_numeric, Nine.Rows.c0312r26_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c0312r27_numeric, Nine.Rows.c0312r27_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c0312r28_numeric, Nine.Rows.c0312r28_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c0312r29_numeric, Nine.Rows.c0312r29_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c0312r30_numeric, Nine.Rows.c0312r30_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c0312r31_numeric, Nine.Rows.c0312r31_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c0312r32_numeric, Nine.Rows.c0312r32_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c0312r33_numeric, Nine.Rows.c0312r33_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c0312r34_numeric, Nine.Rows.c0312r34_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c0312r35_numeric, Nine.Rows.c0312r35_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c0312r36_numeric, Nine.Rows.c0312r36_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c0312r37_numeric, Nine.Rows.c0312r37_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c0312r38_numeric, Nine.Rows.c0312r38_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c0312r39_numeric, Nine.Rows.c0312r39_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c0312r40_numeric, Nine.Rows.c0312r40_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c0312r41_numeric, Nine.Rows.c0312r41_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c0312r42_numeric, Nine.Rows.c0312r42_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.c0312r43_numeric, Nine.Rows.c0312r43_common⟩,
    by simp⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def highCuts := Combine.rowsAt ⟨0,3,1,2⟩ highRows

private theorem highCuts_hold {n : ℕ} {pos : ℕ → ℕ}
    (hn : 2^475000000 ≤ n) (hn9 : 9 ≤ n) (ht : ∀ p, pos p < 9)
    (hd : ∀ p, top n 9 p ∣ n - pos p) (hP : Quad.pack pos = ⟨0,3,1,2⟩) :
    Combine.RowsHold (levels n) highCuts := by
  unfold highCuts
  rw [← hP]
  intro q hq
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
  obtain ⟨hm,ha⟩ := List.mem_filter.mp hr
  obtain ⟨hnumeric,hcommon⟩ := highVerified r hm
  exact Combine.Row.holds_of_joint
    (r.soundAt hn (by decide) hn9 ht hd hnumeric hcommon (Combine.applies_sound ha))

private def rows0312 : List Joint := [Nine.Rows.p10, Nine.Rows.u9, Nine.Rows.v31, Nine.Rows.v41, Nine.Rows.v74]

private theorem valid0312 : Multi.Verified rows0312 :=
  List.forall_mem_cons.mpr ⟨⟨Nine.Rows.p10_numeric, Nine.Rows.p10_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.u9_numeric, Nine.Rows.u9_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v31_numeric, Nine.Rows.v31_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v41_numeric, Nine.Rows.v41_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v74_numeric, Nine.Rows.v74_common⟩,
    by simp⟩⟩⟩⟩⟩

private def tree0312 : Branch.Tree :=
  (.edge 12
   (.edge 46
    (.edge 32 (.edge 178 .leaf (.edge 26 .leaf .leaf))
     (.edge 120 (.edge 282 (.edge 67 .leaf (.edge 77 .leaf .leaf)) (.edge 89 .leaf .leaf))
      (.edge 75 (.edge 67 .leaf (.edge 106 .leaf .leaf)) (.edge 21 .leaf (.edge 74 .leaf .leaf)))))
    (.edge 326 (.edge 56 (.edge 54 .leaf .leaf) (.edge 26 .leaf .leaf))
     (.edge 129 (.edge 99 .leaf (.edge 91 .leaf (.edge 81 .leaf .leaf))) (.edge 25 .leaf .leaf))))
   (.edge 248
    (.edge 32 (.edge 178 .leaf (.edge 26 .leaf (.edge 115 .leaf (.edge 27 .leaf .leaf))))
     (.edge 120 (.edge 77 (.edge 282 .leaf .leaf) (.edge 67 .leaf .leaf))
      (.edge 75 (.edge 67 .leaf (.edge 96 .leaf (.edge 138 .leaf (.edge 69 .leaf .leaf))))
       (.edge 21
        (.edge 65 (.edge 160 .leaf (.edge 74 .leaf .leaf))
         (.edge 280 (.edge 27 (.edge 71 .leaf .leaf) .leaf) (.edge 211 .leaf (.edge 27 .leaf .leaf)))) (.edge 74 (.edge 68 (.edge 69 .leaf .leaf) (.edge 69 .leaf .leaf)) .leaf)))))
    (.edge 66
     (.edge 120 (.edge 77 (.edge 282 .leaf .leaf) (.edge 138 .leaf .leaf))
      (.edge 75
       (.edge 138 (.edge 67 .leaf (.edge 106 .leaf .leaf)) (.edge 69 (.edge 67 .leaf .leaf) .leaf))
       (.edge 74
        (.edge 69 (.edge 67 .leaf (.edge 68 .leaf .leaf))
         (.edge 217 (.edge 21 .leaf .leaf) (.edge 21 .leaf (.combine 3 1 [(21,8),(185,9)])))) (.edge 72 .leaf .leaf))))
     (.edge 20
      (.edge 3
       (.edge 5
        (.edge 0 .leaf
         (.edge 27
          (.edge 16
           (.edge 73 .leaf (.cut 23 ⟨782152,0,735510,0⟩ (.combine 3 1 [(185,29)]) .leaf .leaf .leaf)) .leaf)
          (.edge 16 (.edge 47 (.combine 3 1 [(185,10)]) (.combine 3 1 [(138,11),(47,10)]))
           (.edge 2 (.edge 8 (.combine 3 1 [(68,12),(138,13)]) (.combine 3 1 [(68,14),(138,15)])) (.edge 8 .leaf .leaf)))))
        (.edge 0 .leaf
         (.edge 9
          (.edge 17
           (.edge 2 .leaf
            (.edge 10 .leaf
             (.cut 26 ⟨804888,702822,0,0⟩ .leaf
              (.cut 36 ⟨809493,0,707766,0⟩ (.combine 3 1 [(185,42)]) .leaf
               (.cut 42 ⟨809491,0,707192,0⟩ .leaf .leaf (.cut 47 ⟨809568,0,703590,0⟩ .leaf .leaf .leaf .leaf) .leaf) .leaf) .leaf .leaf)))
           (.edge 2 .leaf
            (.edge 14
             (.cut 27 ⟨816489,0,699777,0⟩ (.cut 26 ⟨804888,702822,0,0⟩ .leaf .leaf .leaf .leaf) .leaf
              (.cut 26 ⟨804888,702822,0,0⟩ .leaf
               (.cut 38 ⟨817423,0,698524,0⟩ .leaf .leaf
                (.cut 31 ⟨817974,702024,0,0⟩
                 (.cut 38 ⟨817698,0,698249,0⟩ .leaf .leaf
                  (.cut 49 ⟨817849,702698,0,0⟩ .leaf (.cut 50 ⟨817865,702590,0,0⟩ .leaf .leaf .leaf .leaf) .leaf .leaf) .leaf) (.cut 31 ⟨818325,701673,0,0⟩ .leaf (.combine 3 1 [(68,38),(138,48)]) .leaf .leaf) .leaf .leaf) .leaf) .leaf .leaf) .leaf)
             (.cut 27 ⟨816834,0,699432,0⟩ .leaf .leaf (.cut 38 ⟨817760,0,698187,0⟩ .leaf .leaf .leaf .leaf) .leaf))))
          (.edge 4
           (.edge 2 .leaf
            (.edge 14 (.cut 26 ⟨804888,702822,0,0⟩ .leaf (.combine 3 1 [(138,31)]) .leaf .leaf) (.combine 3 1 [(68,16),(138,17)])))
           (.edge 6
            (.cut 24 ⟨823077,696997,0,0⟩
             (.cut 24 ⟨821827,698247,0,0⟩
              (.cut 24 ⟨821245,698829,0,0⟩ (.cut 17 ⟨820772,699146,0,0⟩ .leaf .leaf .leaf .leaf) (.cut 45 ⟨821395,698245,0,0⟩ .leaf .leaf .leaf .leaf) .leaf .leaf)
              (.cut 45 ⟨822235,697405,0,0⟩ (.cut 46 ⟨821640,697653,0,0⟩ .leaf .leaf .leaf .leaf) (.combine 3 1 [(68,30),(138,46)]) .leaf .leaf) .leaf .leaf)
             (.cut 30 ⟨823838,0,695728,0⟩ .leaf .leaf (.cut 24 ⟨824314,695760,0,0⟩ .leaf .leaf .leaf .leaf) .leaf) .leaf .leaf) (.cut 25 ⟨828275,0,693955,0⟩ (.combine 3 1 [(185,30)]) .leaf .leaf .leaf))))))
       (.edge 1
        (.edge 0 .leaf
         (.edge 6 (.edge 14 .leaf .leaf)
          (.edge 11
           (.cut 20 ⟨833229,689387,0,0⟩ (.combine 3 1 [(68,25),(138,28)]) (.cut 33 ⟨833999,688151,0,0⟩ .leaf (.combine 3 1 [(68,25),(138,40)]) .leaf .leaf) .leaf .leaf) .leaf)))
        (.edge 7
         (.edge 0 .leaf
          (.cut 21 ⟨845320,0,687037,0⟩
           (.cut 32 ⟨843582,0,0,675564⟩ (.combine 3 1 [(160,39),(46,40)]) .leaf .leaf
            (.cut 39 ⟨843580,0,0,674498⟩ .leaf .leaf .leaf (.cut 40 ⟨842031,676128,0,0⟩ .leaf .leaf .leaf .leaf))) .leaf (.combine 3 1 [(160,18),(46,21)]) .leaf))
         (.edge 15
          (.edge 13 (.cut 21 ⟨846355,0,686002,0⟩ .leaf .leaf .leaf .leaf)
           (.cut 22 ⟨859846,673984,0,0⟩
            (.cut 34 ⟨856152,0,678038,0⟩ .leaf .leaf (.cut 44 ⟨856485,673849,0,0⟩ .leaf .leaf .leaf .leaf) .leaf) (.cut 34 ⟨856961,0,677229,0⟩ .leaf .leaf (.combine 3 1 [(68,41),(138,35)]) .leaf) .leaf .leaf))
          (.cut 19 ⟨874451,0,661671,0⟩ (.cut 22 ⟨864950,668880,0,0⟩ .leaf .leaf .leaf .leaf) .leaf
           (.cut 22 ⟨864950,668880,0,0⟩ .leaf (.cut 43 ⟨875208,0,0,662578⟩ .leaf .leaf .leaf .leaf) .leaf .leaf) .leaf)))))
      (.edge 19
       (.edge 1 .leaf (.edge 7 .leaf (.cut 22 ⟨864950,668880,0,0⟩ .leaf .leaf .leaf .leaf)))
       (.edge 79 (.edge 7 .leaf (.edge 82 .leaf .leaf)) (.edge 85 .leaf (.edge 142 .leaf .leaf))))))))

private theorem checked0312 :
    Branch.checkWith profiles rows0312 ⟨0,3,1,2⟩ edgesUsed highCuts tree0312 = true := by
  decide +kernel

theorem exclude0312 {n j : ℕ} (hij : 9 < j) (hj : j ≤ n/2) {pos : ℕ → ℕ}
    (ht : ∀ p, pos p < 9) (hd : ∀ p, top n 9 p ∣ n-pos p)
    (hbad : ¬∃ q : ℕ, q.Prime ∧ 9 ≤ q ∧ q ∣ Nat.gcd (n.choose 9) (n.choose j))
    (hr : NineRestrictions n) : Quad.pack pos ≠ ⟨0,3,1,2⟩ := by
  have hn14 : 14 ≤ n := by omega
  have hn9 : 9 ≤ n := le_trans (by decide) hn14
  have hfs : ∀ f ∈ profiles, f.bound n pos :=
    List.forall_mem_cons.mpr ⟨P54.bound hij hj ht hd hbad,
      List.forall_mem_cons.mpr ⟨P99.bound hij hj ht hd hbad,
        List.forall_mem_cons.mpr ⟨P164.bound hij hj ht hd hbad,
          List.forall_mem_cons.mpr ⟨P186.bound hij hj ht hd hbad, by simp⟩⟩⟩⟩
  have he : Holds n edgesUsed :=
    holds_append (FinalPairs.verified (nine_large_height hij hj hbad) hn14) <|
      holds_append (PairBounds.verified hr.1 hn14) <|
        holds_append (MoreEdges.verified hr.1 hn14) (Multi.baseEdges_hold hr.1 hn14)
  intro hP
  have ha := highCuts_hold (nine_large_height hij hj hbad) hn9 ht hd hP
  exact Branch.excludeWith hn14 ht hd hr hfs valid0312 he ha checked0312 hP

end Erdos699.Peaks.Nine.Portfolio
