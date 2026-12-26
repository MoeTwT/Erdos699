module

public import Erdos699.NinePermutation
public import Erdos699.NinePairBounds

/-!
# Exclusions using stronger bounds for pairs of peaks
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

private def rows0321 : List Joint := [Nine.Rows.p5, Nine.Rows.u4, Nine.Rows.u8, Nine.Rows.u13]

private theorem valid0321 : Multi.Verified rows0321 :=
  List.forall_mem_cons.mpr ⟨⟨Nine.Rows.p5_numeric, Nine.Rows.p5_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.u4_numeric, Nine.Rows.u4_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.u8_numeric, Nine.Rows.u8_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.u13_numeric, Nine.Rows.u13_common⟩,
    by simp⟩⟩⟩⟩

private def tree0321 : Branch.Tree :=
  (.edge 103
   (.edge 28 (.edge 14 .leaf (.edge 102 (.edge 264 .leaf .leaf) (.edge 57 .leaf .leaf)))
    (.edge 308 (.edge 38 .leaf .leaf) (.edge 111 (.edge 81 .leaf .leaf) (.edge 7 .leaf .leaf))))
   (.edge 230
    (.edge 14 (.edge 160 .leaf .leaf) (.edge 310 (.edge 59 .leaf .leaf) (.edge 57 .leaf .leaf)))
    (.edge 48 (.edge 310 (.edge 59 .leaf .leaf) (.edge 57 .leaf .leaf))
     (.edge 2 (.edge 22 .leaf (.edge 17 .leaf .leaf)) (.edge 1 (.edge 41 .leaf .leaf) (.edge 61 .leaf .leaf))))))

private theorem checked0321 :
    Branch.checkWith profiles rows0321 ⟨0,3,2,1⟩ edgesUsed [] tree0321 = true := by
  decide +kernel

private def aux2013 : List Combine.Row := [Gain.cut0, Gain.cut2, Gain.cut4]

private def rows2013 : List Joint := [Nine.Rows.p9, Nine.Rows.p10, Nine.Rows.s4, Nine.Rows.u1, Nine.Rows.u6, Nine.Rows.v10, Nine.Rows.v41, Nine.Rows.v51, Nine.Rows.v75]

private theorem valid2013 : Multi.Verified rows2013 :=
  List.forall_mem_cons.mpr ⟨⟨Nine.Rows.p9_numeric, Nine.Rows.p9_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.p10_numeric, Nine.Rows.p10_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.s4_numeric, Nine.Rows.s4_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.u1_numeric, Nine.Rows.u1_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.u6_numeric, Nine.Rows.u6_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v10_numeric, Nine.Rows.v10_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v41_numeric, Nine.Rows.v41_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v51_numeric, Nine.Rows.v51_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v75_numeric, Nine.Rows.v75_common⟩,
    by simp⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def tree2013 : Branch.Tree :=
  (.edge 103
   (.edge 28
    (.edge 14 (.edge 160 .leaf (.edge 8 .leaf .leaf))
     (.edge 102 (.edge 264 .leaf .leaf)
      (.edge 57 (.edge 49 .leaf .leaf) (.edge 3 (.edge 54 .leaf .leaf) (.edge 56 .leaf .leaf)))))
    (.edge 308
     (.edge 38 (.edge 36 .leaf (.edge 63 (.edge 162 .leaf .leaf) .leaf))
      (.edge 8
       (.edge 94 (.edge 63 .leaf .leaf)
        (.edge 63 (.edge 5 (.edge 40 (.edge 42 .leaf .leaf) (.edge 52 .leaf .leaf)) .leaf) .leaf))
       (.edge 108 (.edge 63 (.edge 75 .leaf (.edge 76 .leaf .leaf)) .leaf) (.edge 11 .leaf .leaf))))
     (.edge 111
      (.edge 81 (.edge 100 .leaf (.edge 4 .leaf .leaf))
       (.edge 73 (.edge 4 (.edge 34 .leaf (.edge 10 .leaf .leaf)) (.edge 37 .leaf .leaf)) (.edge 63 (.edge 34 .leaf .leaf) .leaf)))
      (.edge 7 (.edge 112 (.edge 4 .leaf .leaf) (.edge 72 .leaf .leaf))
       (.edge 73 (.edge 4 (.edge 34 .leaf (.edge 10 .leaf .leaf)) (.edge 37 .leaf .leaf)) (.edge 63 .leaf .leaf))))))
   (.edge 230
    (.edge 14 (.edge 160 .leaf (.edge 8 .leaf (.edge 97 .leaf (.edge 29 .leaf .leaf))))
     (.edge 310 (.edge 59 (.edge 264 .leaf .leaf) .leaf)
      (.edge 57 (.edge 49 .leaf (.edge 78 .leaf .leaf))
       (.edge 56 (.edge 3 .leaf (.edge 50 .leaf .leaf)) (.edge 237 (.edge 9 .leaf .leaf) (.edge 54 .leaf (.edge 9 .leaf .leaf)))))))
    (.edge 48
     (.edge 310 (.edge 59 (.edge 264 .leaf .leaf) .leaf)
      (.edge 57 (.edge 120 (.edge 49 .leaf .leaf) .leaf) (.edge 56 (.edge 51 (.edge 49 .leaf .leaf) .leaf) (.edge 54 .leaf .leaf))))
     (.edge 2 (.edge 22 (.edge 30 (.edge 126 .leaf .leaf) .leaf) (.edge 17 .leaf .leaf)) (.edge 1 (.edge 41 .leaf .leaf) .leaf)))))

private theorem checked2013 :
    Branch.checkWith profiles rows2013 ⟨2,0,1,3⟩ edgesUsed aux2013 tree2013 = true := by
  decide +kernel

private def rows2130 : List Joint := [Nine.Rows.p1, Nine.Rows.p7, Nine.Rows.p9, Nine.Rows.s8, Nine.Rows.v10, Nine.Rows.v84, Nine.Rows.v91, Nine.Rows.v94]

private theorem valid2130 : Multi.Verified rows2130 :=
  List.forall_mem_cons.mpr ⟨⟨Nine.Rows.p1_numeric, Nine.Rows.p1_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.p7_numeric, Nine.Rows.p7_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.p9_numeric, Nine.Rows.p9_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.s8_numeric, Nine.Rows.s8_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v10_numeric, Nine.Rows.v10_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v84_numeric, Nine.Rows.v84_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v91_numeric, Nine.Rows.v91_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v94_numeric, Nine.Rows.v94_common⟩,
    by simp⟩⟩⟩⟩⟩⟩⟩⟩

private def tree2130 : Branch.Tree :=
  (.edge 103
   (.edge 28
    (.edge 14 (.edge 160 (.edge 36 (.edge 81 .leaf .leaf) .leaf) (.edge 8 .leaf .leaf)) (.edge 102 (.edge 264 .leaf .leaf) (.edge 57 .leaf .leaf)))
    (.edge 308 (.edge 38 (.edge 36 (.edge 81 .leaf .leaf) .leaf) (.edge 8 .leaf .leaf))
     (.edge 111 (.edge 81 (.edge 100 .leaf .leaf) .leaf) (.edge 7 (.edge 112 .leaf .leaf) .leaf))))
   (.edge 230
    (.edge 14 (.edge 160 (.edge 36 (.edge 212 .leaf .leaf) .leaf) (.edge 8 .leaf .leaf))
     (.edge 310 (.edge 59 .leaf .leaf) (.edge 57 .leaf (.edge 56 .leaf (.edge 237 .leaf .leaf)))))
    (.edge 48 (.edge 310 .leaf (.edge 57 .leaf .leaf))
     (.edge 2
      (.edge 22
       (.edge 30 (.edge 126 .leaf .leaf) (.edge 126 .leaf (.edge 26 .leaf (.edge 20 .leaf (.edge 24 .leaf .leaf)))))
       (.edge 17
        (.edge 126 .leaf
         (.edge 21 (.edge 32 .leaf (.edge 19 .leaf .leaf)) (.edge 27 (.edge 183 .leaf (.edge 25 .leaf .leaf)) .leaf)))
        (.edge 127 .leaf (.edge 137 .leaf (.edge 39 (.edge 41 .leaf .leaf) (.edge 23 .leaf .leaf)))))) (.edge 1 (.edge 41 .leaf .leaf) .leaf)))))

private theorem checked2130 :
    Branch.checkWith profiles rows2130 ⟨2,1,3,0⟩ edgesUsed [] tree2130 = true := by
  decide +kernel

private def aux2310 : List Combine.Row := [Gain.cut0, Gain.cut1, Gain.cut2]

private def rows2310 : List Joint := [Nine.Rows.p7, Nine.Rows.p9, Nine.Rows.s4, Nine.Rows.s8, Nine.Rows.v10, Nine.Rows.v13, Nine.Rows.v26, Nine.Rows.v29, Nine.Rows.v31, Nine.Rows.v54, Nine.Rows.v80, Nine.Rows.v84, Nine.Rows.v102]

private theorem valid2310 : Multi.Verified rows2310 :=
  List.forall_mem_cons.mpr ⟨⟨Nine.Rows.p7_numeric, Nine.Rows.p7_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.p9_numeric, Nine.Rows.p9_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.s4_numeric, Nine.Rows.s4_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.s8_numeric, Nine.Rows.s8_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v10_numeric, Nine.Rows.v10_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v13_numeric, Nine.Rows.v13_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v26_numeric, Nine.Rows.v26_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v29_numeric, Nine.Rows.v29_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v31_numeric, Nine.Rows.v31_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v54_numeric, Nine.Rows.v54_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v80_numeric, Nine.Rows.v80_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v84_numeric, Nine.Rows.v84_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v102_numeric, Nine.Rows.v102_common⟩,
    by simp⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def tree2310 : Branch.Tree :=
  (.edge 103
   (.edge 28
    (.edge 14 (.edge 160 (.edge 36 .leaf .leaf) (.edge 8 .leaf .leaf))
     (.edge 102 (.edge 264 (.edge 49 .leaf .leaf) .leaf) (.edge 57 (.edge 49 .leaf .leaf) (.edge 3 .leaf .leaf))))
    (.edge 308
     (.edge 38
      (.edge 36 (.edge 81 (.edge 100 .leaf .leaf) (.edge 63 .leaf .leaf))
       (.edge 63
        (.edge 162 (.edge 34 (.edge 33 .leaf .leaf) (.edge 33 .leaf .leaf)) (.edge 31 .leaf (.edge 5 (.edge 13 .leaf (.edge 45 .leaf .leaf)) .leaf))) (.edge 162 .leaf .leaf)))
      (.edge 8
       (.edge 94 (.edge 63 (.edge 5 (.edge 160 (.edge 46 .leaf .leaf) .leaf) .leaf) .leaf)
        (.edge 63 (.edge 5 (.edge 40 (.edge 42 (.edge 43 .leaf .leaf) .leaf) .leaf) .leaf) .leaf)) (.edge 108 (.edge 63 .leaf .leaf) .leaf)))
     (.edge 111
      (.edge 81
       (.edge 100 .leaf (.edge 4 (.edge 36 .leaf (.edge 10 (.edge 33 .leaf .leaf) .leaf)) .leaf))
       (.edge 73
        (.edge 4
         (.edge 34 (.edge 10 (.edge 36 .leaf (.edge 33 .leaf .leaf)) (.edge 36 .leaf .leaf)) (.edge 10 (.edge 33 .leaf .leaf) (.edge 35 .leaf .leaf))) (.edge 37 .leaf (.edge 34 .leaf .leaf)))
        (.edge 63 (.edge 34 (.edge 36 .leaf (.edge 33 .leaf .leaf)) (.edge 33 .leaf .leaf)) (.edge 34 .leaf .leaf))))
      (.edge 7 (.edge 112 (.edge 4 .leaf .leaf) .leaf)
       (.edge 73
        (.edge 4
         (.edge 34 (.edge 10 (.edge 33 .leaf .leaf) .leaf) (.edge 10 (.edge 33 .leaf .leaf) (.edge 35 .leaf .leaf))) .leaf) (.edge 63 (.edge 34 (.edge 33 .leaf .leaf) (.edge 33 .leaf .leaf)) .leaf))))))
   (.edge 230
    (.edge 14
     (.edge 160 (.edge 36 .leaf (.edge 107 .leaf (.edge 13 .leaf .leaf)))
      (.edge 8 .leaf
       (.edge 97 .leaf
        (.edge 29 (.edge 44 (.edge 9 .leaf .leaf) (.edge 9 .leaf .leaf)) (.edge 28 .leaf .leaf)))))
     (.edge 310 (.edge 59 (.edge 264 .leaf .leaf) .leaf)
      (.edge 57 (.edge 49 .leaf .leaf) (.edge 56 .leaf (.edge 237 (.edge 9 .leaf .leaf) .leaf)))))
    (.edge 48
     (.edge 310 (.edge 59 (.edge 264 .leaf .leaf) .leaf) (.edge 57 (.edge 120 (.edge 49 .leaf .leaf) .leaf) .leaf))
     (.edge 2
      (.edge 22
       (.edge 30 (.edge 126 .leaf (.edge 9 .leaf (.edge 28 .leaf .leaf))) (.edge 126 .leaf (.edge 26 .leaf (.edge 20 .leaf .leaf))))
       (.edge 17 (.edge 126 .leaf (.edge 21 (.edge 32 .leaf .leaf) (.edge 27 .leaf .leaf))) (.edge 127 .leaf (.edge 137 .leaf (.edge 39 .leaf (.edge 23 .leaf .leaf)))))) (.edge 1 .leaf .leaf)))))

private theorem checked2310 :
    Branch.checkWith profiles rows2310 ⟨2,3,1,0⟩ edgesUsed aux2310 tree2310 = true := by
  decide +kernel

private def rows3102 : List Joint := [Nine.Rows.p6, Nine.Rows.p9, Nine.Rows.p10, Nine.Rows.s4, Nine.Rows.s5, Nine.Rows.v3, Nine.Rows.v13, Nine.Rows.v41, Nine.Rows.v74, Nine.Rows.v77, Nine.Rows.v80]

private theorem valid3102 : Multi.Verified rows3102 :=
  List.forall_mem_cons.mpr ⟨⟨Nine.Rows.p6_numeric, Nine.Rows.p6_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.p9_numeric, Nine.Rows.p9_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.p10_numeric, Nine.Rows.p10_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.s4_numeric, Nine.Rows.s4_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.s5_numeric, Nine.Rows.s5_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v3_numeric, Nine.Rows.v3_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v13_numeric, Nine.Rows.v13_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v41_numeric, Nine.Rows.v41_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v74_numeric, Nine.Rows.v74_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v77_numeric, Nine.Rows.v77_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v80_numeric, Nine.Rows.v80_common⟩,
    by simp⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def tree3102 : Branch.Tree :=
  (.edge 103
   (.edge 28
    (.edge 14 (.edge 160 .leaf (.edge 8 .leaf .leaf))
     (.edge 102
      (.edge 264 (.edge 49 .leaf (.edge 59 .leaf .leaf)) (.edge 59 (.edge 71 .leaf .leaf) .leaf))
      (.edge 57 (.edge 49 .leaf (.edge 88 (.edge 58 .leaf .leaf) (.edge 78 .leaf .leaf))) (.edge 3 (.edge 54 .leaf .leaf) (.edge 56 .leaf .leaf)))))
    (.edge 308
     (.edge 38 (.edge 36 .leaf (.edge 63 .leaf .leaf))
      (.edge 8
       (.edge 94 (.edge 63 .leaf .leaf) (.edge 63 (.edge 5 (.edge 40 (.edge 42 .leaf .leaf) .leaf) .leaf) .leaf))
       (.edge 108 (.edge 63 (.edge 75 .leaf (.edge 76 .leaf .leaf)) .leaf) (.edge 11 .leaf .leaf))))
     (.edge 111 (.edge 81 (.edge 100 .leaf .leaf) (.edge 73 .leaf .leaf)) (.edge 7 (.edge 112 .leaf .leaf) (.edge 73 .leaf .leaf)))))
   (.edge 230
    (.edge 14 (.edge 160 .leaf (.edge 8 .leaf (.edge 97 .leaf (.edge 29 .leaf .leaf))))
     (.edge 310 (.edge 59 (.edge 264 .leaf (.edge 71 .leaf .leaf)) (.edge 49 .leaf .leaf))
      (.edge 57 (.edge 49 .leaf (.edge 78 (.edge 88 .leaf .leaf) (.edge 120 .leaf .leaf)))
       (.edge 56 (.edge 3 .leaf (.edge 50 (.edge 51 .leaf .leaf) .leaf)) (.edge 237 (.edge 9 .leaf .leaf) (.edge 54 .leaf (.edge 9 .leaf .leaf)))))))
    (.edge 48
     (.edge 310 (.edge 59 (.edge 264 .leaf (.edge 71 .leaf .leaf)) .leaf)
      (.edge 57
       (.edge 120 (.edge 49 .leaf (.edge 88 (.edge 58 .leaf .leaf) (.edge 78 .leaf .leaf))) (.edge 51 (.edge 49 .leaf .leaf) .leaf))
       (.edge 56 (.edge 51 (.edge 49 .leaf (.edge 50 .leaf .leaf)) .leaf) (.edge 54 .leaf .leaf))))
     (.edge 2
      (.edge 22
       (.edge 30 (.edge 126 .leaf (.edge 9 .leaf (.edge 28 .leaf .leaf))) (.edge 126 .leaf (.edge 26 .leaf .leaf))) (.edge 17 (.edge 126 .leaf .leaf) .leaf)) .leaf))))

private theorem checked3102 :
    Branch.checkWith profiles rows3102 ⟨3,1,0,2⟩ edgesUsed [] tree3102 = true := by
  decide +kernel

private def rows3201 : List Joint := [Nine.Rows.p1, Nine.Rows.p9, Nine.Rows.p10, Nine.Rows.v8, Nine.Rows.v10, Nine.Rows.v41, Nine.Rows.v78, Nine.Rows.v91]

private theorem valid3201 : Multi.Verified rows3201 :=
  List.forall_mem_cons.mpr ⟨⟨Nine.Rows.p1_numeric, Nine.Rows.p1_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.p9_numeric, Nine.Rows.p9_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.p10_numeric, Nine.Rows.p10_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v8_numeric, Nine.Rows.v8_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v10_numeric, Nine.Rows.v10_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v41_numeric, Nine.Rows.v41_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v78_numeric, Nine.Rows.v78_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v91_numeric, Nine.Rows.v91_common⟩,
    by simp⟩⟩⟩⟩⟩⟩⟩⟩

private def tree3201 : Branch.Tree :=
  (.edge 103
   (.edge 28
    (.edge 14 (.edge 160 .leaf (.edge 8 .leaf .leaf))
     (.edge 102
      (.edge 264 (.edge 49 .leaf (.edge 59 .leaf .leaf)) (.edge 59 (.edge 71 .leaf .leaf) .leaf))
      (.edge 57
       (.edge 49 .leaf
        (.edge 88 (.edge 58 (.edge 59 .leaf .leaf) .leaf) (.edge 78 (.edge 70 .leaf .leaf) .leaf))) (.edge 3 (.edge 54 .leaf .leaf) (.edge 56 (.edge 50 .leaf .leaf) .leaf))))) (.edge 308 (.edge 38 .leaf (.edge 8 .leaf .leaf)) (.edge 111 .leaf .leaf)))
   (.edge 230
    (.edge 14 (.edge 160 (.edge 36 .leaf .leaf) (.edge 8 .leaf .leaf))
     (.edge 310 (.edge 59 (.edge 264 .leaf (.edge 71 .leaf .leaf)) (.edge 49 .leaf .leaf))
      (.edge 57
       (.edge 49 .leaf
        (.edge 78 (.edge 88 (.edge 58 (.edge 59 .leaf .leaf) .leaf) (.edge 70 .leaf .leaf)) (.edge 120 .leaf .leaf)))
       (.edge 56 (.edge 3 .leaf (.edge 50 (.edge 51 .leaf .leaf) .leaf)) (.edge 237 (.edge 9 (.edge 262 .leaf .leaf) .leaf) (.edge 54 .leaf .leaf))))))
    (.edge 48
     (.edge 310
      (.edge 59 (.edge 264 .leaf (.edge 71 .leaf .leaf)) (.edge 120 (.edge 49 .leaf .leaf) .leaf))
      (.edge 57
       (.edge 120
        (.edge 49 .leaf
         (.edge 88 (.edge 58 (.edge 59 .leaf .leaf) .leaf) (.edge 78 (.edge 70 .leaf .leaf) .leaf))) (.edge 51 (.edge 49 .leaf .leaf) .leaf))
       (.edge 56 (.edge 51 (.edge 49 .leaf (.edge 50 .leaf .leaf)) .leaf) (.edge 54 .leaf .leaf))))
     (.edge 2
      (.edge 22 (.edge 30 (.edge 126 .leaf (.edge 9 .leaf .leaf)) (.edge 126 .leaf .leaf)) (.edge 17 .leaf .leaf)) (.edge 1 .leaf .leaf)))))

private theorem checked3201 :
    Branch.checkWith profiles rows3201 ⟨3,2,0,1⟩ edgesUsed [] tree3201 = true := by
  decide +kernel

def remaining9 : List Quad := [
  ⟨0,1,3,2⟩, ⟨0,2,3,1⟩, ⟨0,3,1,2⟩, ⟨1,0,2,3⟩, ⟨1,2,0,3⟩,
  ⟨1,3,2,0⟩, ⟨2,0,3,1⟩, ⟨3,0,2,1⟩, ⟨3,1,2,0⟩]

theorem remaining9_length : remaining9.length = 9 := by decide +kernel

theorem remaining9_nodup : remaining9.Nodup := by decide +kernel

theorem remaining9_subset {q : Quad} (hq : q ∈ remaining9) : q ∈ remaining15 := by
  have h : ∀ p ∈ remaining9, p ∈ remaining15 := by decide +kernel
  exact h q hq

theorem mem_remaining9 {n j : ℕ} (hij : 9 < j) (hj : j ≤ n/2) {pos : ℕ → ℕ}
    (ht : ∀ p, pos p < 9) (hd : ∀ p, top n 9 p ∣ n-pos p)
    (hbad : ¬∃ q : ℕ, q.Prime ∧ 9 ≤ q ∧ q ∣ Nat.gcd (n.choose 9) (n.choose j))
    (hr : NineRestrictions n) : Quad.pack pos ∈ remaining9 := by
  have hn14 : 14 ≤ n := by omega
  have hn9 : 9 ≤ n := le_trans (by decide) hn14
  have hfs : ∀ f ∈ profiles, f.bound n pos :=
    List.forall_mem_cons.mpr ⟨P54.bound hij hj ht hd hbad,
      List.forall_mem_cons.mpr ⟨P99.bound hij hj ht hd hbad,
        List.forall_mem_cons.mpr ⟨P164.bound hij hj ht hd hbad, by simp⟩⟩⟩
  have he : Holds n edgesUsed :=
    holds_append (PairBounds.verified hr.1 hn14) <|
      holds_append (MoreEdges.verified hr.1 hn14) (Multi.baseEdges_hold hr.1 hn14)
  have hc : ∀ p ∈ remaining15,
      p ≠ ⟨0,3,2,1⟩ → p ≠ ⟨2,0,1,3⟩ → p ≠ ⟨2,1,3,0⟩ → p ≠ ⟨2,3,1,0⟩ → p ≠ ⟨3,1,0,2⟩ → p ≠ ⟨3,2,0,1⟩ →
      p ∈ remaining9 := by decide +kernel
  have ha2013 : Combine.RowsHold (levels n) aux2013 :=
    Combine.RowsHold.cons (Gain.cut0_holds hr.1 hn9) <|
    Combine.RowsHold.cons (Gain.cut2_holds hr.1 hn9) <|
    Combine.RowsHold.cons (Gain.cut4_holds hr.1 hn9) <|
    Combine.RowsHold.nil _
  have ha2310 : Combine.RowsHold (levels n) aux2310 :=
    Combine.RowsHold.cons (Gain.cut0_holds hr.1 hn9) <|
    Combine.RowsHold.cons (Gain.cut1_holds hr.1 hn9) <|
    Combine.RowsHold.cons (Gain.cut2_holds hr.1 hn9) <|
    Combine.RowsHold.nil _
  exact hc _ (mem_remaining15 hij hj ht hd hbad hr)
    (Branch.excludeWith hn14 ht hd hr hfs valid0321 he (Combine.RowsHold.nil _) checked0321)
    (Branch.excludeWith hn14 ht hd hr hfs valid2013 he ha2013 checked2013)
    (Branch.excludeWith hn14 ht hd hr hfs valid2130 he (Combine.RowsHold.nil _) checked2130)
    (Branch.excludeWith hn14 ht hd hr hfs valid2310 he ha2310 checked2310)
    (Branch.excludeWith hn14 ht hd hr hfs valid3102 he (Combine.RowsHold.nil _) checked3102)
    (Branch.excludeWith hn14 ht hd hr hfs valid3201 he (Combine.RowsHold.nil _) checked3201)

end Erdos699.Peaks.Nine.Portfolio
