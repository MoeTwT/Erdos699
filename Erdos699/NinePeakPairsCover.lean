module

public import Erdos699.NinePairBoundsCover
public import Erdos699.NineCappedPairs
public import Erdos699.NinePeakPairs

/-!
# A combined exclusion for the permutation (1,3,2,0)
-/

@[expose] public section
namespace Erdos699.Peaks.Nine.Portfolio
open Slots Fourteen

set_option exponentiation.threshold 1000000000
set_option maxRecDepth 16000
set_option maxHeartbeats 12000000

private def profiles : List Multi.Profile :=
  [⟨P54.m,181,5187⟩, ⟨P99.m,289,9089⟩, ⟨P164.m,462,17878⟩]

private def edgesUsed :=
  PeakPairs.edges ++ (PairBounds.edges ++ (MoreEdges.edges ++ Multi.baseEdges))

private def aux1320 : List Combine.Row := [Gain.cut0, Gain.cut2]

private def rows1320 : List Joint := [Nine.Rows.p7, Nine.Rows.p9, Nine.Rows.s4, Nine.Rows.u1, Nine.Rows.u6, Nine.Rows.v13, Nine.Rows.v26, Nine.Rows.v41, Nine.Rows.v74, Nine.Rows.w1, Nine.Rows.w2, Nine.Rows.w3, Nine.Rows.w4, Nine.Rows.w5, Nine.Rows.w6, Nine.Rows.w7, Nine.Rows.w8, Nine.Rows.w9, Nine.Rows.w10, Nine.Rows.w11, Nine.Rows.w12]

private theorem valid1320 : Multi.Verified rows1320 :=
  List.forall_mem_cons.mpr ⟨⟨Nine.Rows.p7_numeric, Nine.Rows.p7_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.p9_numeric, Nine.Rows.p9_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.s4_numeric, Nine.Rows.s4_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.u1_numeric, Nine.Rows.u1_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.u6_numeric, Nine.Rows.u6_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v13_numeric, Nine.Rows.v13_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v26_numeric, Nine.Rows.v26_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v41_numeric, Nine.Rows.v41_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v74_numeric, Nine.Rows.v74_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.w1_numeric, Nine.Rows.w1_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.w2_numeric, Nine.Rows.w2_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.w3_numeric, Nine.Rows.w3_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.w4_numeric, Nine.Rows.w4_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.w5_numeric, Nine.Rows.w5_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.w6_numeric, Nine.Rows.w6_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.w7_numeric, Nine.Rows.w7_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.w8_numeric, Nine.Rows.w8_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.w9_numeric, Nine.Rows.w9_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.w10_numeric, Nine.Rows.w10_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.w11_numeric, Nine.Rows.w11_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.w12_numeric, Nine.Rows.w12_common⟩,
    by simp⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def tree1320 : Branch.Tree :=
  (.edge 107
   (.edge 32
    (.edge 18 (.edge 164 (.edge 40 .leaf (.edge 3 .leaf .leaf)) (.edge 12 .leaf .leaf))
     (.edge 106 (.edge 268 (.edge 53 .leaf .leaf) .leaf) (.edge 61 (.edge 53 .leaf .leaf) (.edge 7 .leaf .leaf))))
    (.edge 312
     (.edge 1
      (.edge 2 (.edge 40 (.edge 104 (.edge 87 .leaf .leaf) .leaf) (.edge 0 .leaf .leaf))
       (.edge 67
        (.edge 3
         (.edge 0
          (.edge 88
           (.edge 90 .leaf
            (.cut 24 ⟨649043,810182,0,825018⟩ .leaf (.cut 24 ⟨653061,806164,0,825018⟩ .leaf .leaf .leaf .leaf) .leaf .leaf))
           (.cut 24 ⟨651320,807905,0,825018⟩ .leaf
            (.cut 24 ⟨653061,806164,0,825018⟩ .leaf
             (.cut 21 ⟨0,0,530920,877212⟩ .leaf .leaf
              (.cut 13 ⟨674995,805048,0,0⟩
               (.cut 20 ⟨674774,805503,0,0⟩ (.cut 23 ⟨630422,0,0,883080⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf) .leaf .leaf .leaf) .leaf) .leaf .leaf) .leaf .leaf))
          (.edge 88 .leaf
           (.cut 24 ⟨651320,807905,0,825018⟩ .leaf (.combine 2 1 [(148,15),(84,13),(42,24)]) .leaf .leaf)))
         (.edge 35
          (.edge 88
           (.edge 90 (.cut 24 ⟨648122,811103,0,825018⟩ .leaf .leaf .leaf .leaf) (.cut 24 ⟨649043,810182,0,825018⟩ .leaf .leaf .leaf .leaf))
           (.cut 24 ⟨651320,807905,0,825018⟩ .leaf (.combine 2 1 [(148,16),(84,13),(42,24)]) .leaf .leaf))
          (.edge 88
           (.edge 90
            (.cut 24 ⟨648122,811103,0,825018⟩ .leaf
             (.cut 24 ⟨653061,806164,0,825018⟩ .leaf (.cut 17 ⟨0,0,556116,860162⟩ .leaf .leaf .leaf .leaf) .leaf .leaf) .leaf .leaf)
            (.cut 24 ⟨649043,810182,0,825018⟩ .leaf (.cut 17 ⟨0,0,556116,860162⟩ .leaf .leaf .leaf (.combine 2 1 [(148,22),(42,24)])) .leaf .leaf))
           (.cut 24 ⟨651320,807905,0,825018⟩ .leaf
            (.cut 17 ⟨0,0,556116,860162⟩ .leaf .leaf .leaf (.combine 2 1 [(148,22),(84,20),(42,24)])) .leaf .leaf)))) .leaf))
      (.edge 12
       (.edge 67
        (.edge 98
         (.edge 9 (.edge 164 (.cut 24 ⟨653061,806164,0,825018⟩ .leaf .leaf .leaf .leaf) .leaf) .leaf)
         (.edge 9
          (.edge 44
           (.edge 46
            (.edge 47
             (.edge 15 (.edge 236 .leaf (.combine 2 1 [(148,14),(126,5)])) (.edge 236 .leaf (.combine 2 1 [(148,12),(126,5)]))) (.edge 236 .leaf (.combine 2 1 [(148,12),(126,13)])))
            (.edge 20 (.edge 236 .leaf (.cut 12 ⟨0,0,595314,790240⟩ .leaf .leaf .leaf .leaf)) (.edge 236 .leaf (.cut 12 ⟨0,0,595314,790240⟩ .leaf .leaf .leaf .leaf))))
           (.edge 56
            (.edge 19 (.edge 236 .leaf (.cut 12 ⟨0,0,595314,790240⟩ .leaf .leaf .leaf .leaf)) (.edge 236 .leaf (.cut 12 ⟨0,0,595314,790240⟩ .leaf .leaf .leaf .leaf))) (.edge 236 .leaf (.cut 24 ⟨653061,818637,0,812545⟩ .leaf .leaf .leaf .leaf)))) .leaf)) .leaf) (.edge 112 (.edge 67 .leaf .leaf) .leaf)))
     (.edge 115
      (.edge 2
       (.edge 104 (.edge 87 .leaf .leaf) (.edge 8 (.edge 40 .leaf (.edge 0 .leaf .leaf)) (.edge 40 .leaf .leaf)))
       (.edge 77
        (.edge 8 (.edge 14 (.edge 3 (.edge 0 .leaf .leaf) .leaf) (.edge 39 .leaf .leaf)) (.edge 41 .leaf (.cut 25 ⟨604477,863445,0,860665⟩ .leaf .leaf .leaf .leaf)))
        (.edge 67
         (.edge 3
          (.edge 0
           (.edge 90 .leaf
            (.edge 88
             (.cut 24 ⟨649043,810182,0,825018⟩ .leaf (.cut 24 ⟨653061,806164,0,825018⟩ .leaf .leaf .leaf .leaf) .leaf .leaf)
             (.cut 24 ⟨651320,807905,0,825018⟩ .leaf
              (.cut 24 ⟨653061,806164,0,825018⟩ .leaf
               (.cut 21 ⟨0,0,530920,877212⟩ .leaf .leaf
                (.cut 13 ⟨674995,805048,0,0⟩
                 (.cut 20 ⟨674774,805503,0,0⟩ (.cut 23 ⟨630422,0,0,883080⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf) .leaf .leaf .leaf) .leaf) .leaf .leaf) .leaf .leaf)))
           (.edge 90 .leaf
            (.edge 88 .leaf
             (.cut 24 ⟨651320,807905,0,825018⟩ .leaf (.combine 2 1 [(148,15),(84,13),(42,24)]) .leaf .leaf))))
          (.edge 90 .leaf
           (.edge 88 .leaf
            (.cut 24 ⟨651320,807905,0,825018⟩ .leaf (.combine 2 1 [(148,19),(84,13),(42,24)]) .leaf .leaf)))) .leaf)))
      (.edge 11 (.edge 116 (.edge 8 (.edge 0 .leaf .leaf) .leaf) .leaf)
       (.edge 77
        (.edge 8
         (.edge 2 (.edge 0 .leaf .leaf) (.edge 14 (.edge 3 (.edge 0 .leaf .leaf) .leaf) (.edge 39 .leaf .leaf)))
         (.edge 2 .leaf (.edge 41 .leaf (.cut 25 ⟨604477,863445,0,860665⟩ .leaf .leaf .leaf .leaf))))
        (.edge 67
         (.edge 2 (.edge 0 .leaf .leaf)
          (.edge 3
           (.edge 0
            (.edge 90 .leaf
             (.edge 88
              (.cut 24 ⟨649043,810182,0,825018⟩ .leaf (.cut 24 ⟨653061,806164,0,825018⟩ .leaf .leaf .leaf .leaf) .leaf .leaf)
              (.cut 24 ⟨651320,807905,0,825018⟩ .leaf
               (.cut 24 ⟨653061,806164,0,825018⟩ .leaf
                (.cut 21 ⟨0,0,530920,877212⟩ .leaf .leaf
                 (.cut 13 ⟨674995,805048,0,0⟩
                  (.cut 20 ⟨674774,805503,0,0⟩ (.cut 23 ⟨630422,0,0,883080⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf) .leaf .leaf .leaf) .leaf) .leaf .leaf) .leaf .leaf)))
            (.edge 90 .leaf
             (.edge 88 .leaf
              (.cut 24 ⟨651320,807905,0,825018⟩ .leaf (.combine 2 1 [(148,15),(84,13),(42,24)]) .leaf .leaf))))
           (.edge 90 .leaf
            (.edge 88 .leaf
             (.cut 24 ⟨651320,807905,0,825018⟩ .leaf (.combine 2 1 [(148,19),(84,13),(42,24)]) .leaf .leaf))))) (.edge 2 .leaf .leaf)))))))
   (.edge 234
    (.edge 18
     (.edge 164
      (.edge 2 (.edge 40 .leaf .leaf) (.edge 1 (.edge 3 .leaf (.edge 35 .leaf .leaf)) .leaf))
      (.edge 12 .leaf
       (.edge 101 .leaf
        (.edge 33 (.edge 48 (.edge 13 .leaf .leaf) (.edge 13 .leaf .leaf)) (.edge 32 .leaf .leaf)))))
     (.edge 314 (.edge 63 (.edge 268 .leaf .leaf) (.edge 53 .leaf .leaf))
      (.edge 61 (.edge 53 .leaf .leaf)
       (.edge 60 (.edge 7 .leaf .leaf)
        (.edge 241 (.edge 13 (.edge 266 (.edge 57 .leaf .leaf) .leaf) .leaf) (.edge 58 .leaf .leaf))))))
    (.edge 52
     (.edge 314 (.edge 63 (.edge 268 .leaf .leaf) .leaf)
      (.edge 61 (.edge 124 (.edge 53 .leaf .leaf) (.edge 55 .leaf .leaf)) (.edge 60 (.edge 55 (.edge 53 .leaf .leaf) .leaf) (.edge 58 .leaf .leaf))))
     (.edge 6
      (.edge 26 (.edge 34 (.edge 130 .leaf .leaf) (.edge 130 .leaf .leaf)) (.edge 21 (.edge 130 .leaf .leaf) (.edge 131 .leaf .leaf)))
      (.edge 5 (.edge 45 .leaf (.edge 131 .leaf (.edge 27 .leaf .leaf))) (.edge 65 .leaf .leaf))))))

private theorem checked1320 :
    Branch.checkWith profiles rows1320 ⟨1,3,2,0⟩ edgesUsed aux1320 tree1320 = true := by
  decide +kernel

def remaining8 : List Quad := [
  ⟨0,1,3,2⟩, ⟨0,2,3,1⟩, ⟨0,3,1,2⟩, ⟨1,0,2,3⟩, ⟨1,2,0,3⟩,
  ⟨2,0,3,1⟩, ⟨3,0,2,1⟩, ⟨3,1,2,0⟩]

theorem remaining8_length : remaining8.length = 8 := by decide +kernel

theorem remaining8_nodup : remaining8.Nodup := by decide +kernel

theorem remaining8_subset {q : Quad} (hq : q ∈ remaining8) : q ∈ remaining9 := by
  have h : ∀ p ∈ remaining8, p ∈ remaining9 := by decide +kernel
  exact h q hq

theorem mem_remaining8 {n j : ℕ} (hij : 9 < j) (hj : j ≤ n/2) {pos : ℕ → ℕ}
    (ht : ∀ p, pos p < 9) (hd : ∀ p, top n 9 p ∣ n-pos p)
    (hbad : ¬∃ q : ℕ, q.Prime ∧ 9 ≤ q ∧ q ∣ Nat.gcd (n.choose 9) (n.choose j))
    (hr : NineRestrictions n) : Quad.pack pos ∈ remaining8 := by
  have hn14 : 14 ≤ n := by omega
  have hn9 : 9 ≤ n := le_trans (by decide) hn14
  have hfs : ∀ f ∈ profiles, f.bound n pos :=
    List.forall_mem_cons.mpr ⟨P54.bound hij hj ht hd hbad,
      List.forall_mem_cons.mpr ⟨P99.bound hij hj ht hd hbad,
        List.forall_mem_cons.mpr ⟨P164.bound hij hj ht hd hbad, by simp⟩⟩⟩
  have he : Holds n edgesUsed :=
    holds_append (PeakPairs.verified hr.1 hn14) <|
      holds_append (PairBounds.verified hr.1 hn14) <|
        holds_append (MoreEdges.verified hr.1 hn14) (Multi.baseEdges_hold hr.1 hn14)
  have hc : ∀ p ∈ remaining9,
      p ≠ ⟨1,3,2,0⟩ →
      p ∈ remaining8 := by decide +kernel
  have ha : Combine.RowsHold (levels n) aux1320 :=
    Combine.RowsHold.cons (Gain.cut0_holds hr.1 hn9) <|
    Combine.RowsHold.cons (Gain.cut2_holds hr.1 hn9) <|
    Combine.RowsHold.nil _
  exact hc _ (mem_remaining9 hij hj ht hd hbad hr)
    (Branch.excludeWith hn14 ht hd hr hfs valid1320 he ha checked1320)

end Erdos699.Peaks.Nine.Portfolio
