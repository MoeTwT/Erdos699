module

public import Erdos699.NineBranchCover
public import Erdos699.NineCoincident
public import Erdos699.NineMiddle

/-!
# Ruling out coincident peak positions
-/

@[expose] public section
namespace Erdos699.Peaks.Nine.Portfolio
open Slots Fourteen

set_option exponentiation.threshold 1000000000
set_option maxRecDepth 16000
set_option maxHeartbeats 12000000

private def profiles : List Multi.Profile :=
  [⟨P54.m,181,5187⟩, ⟨P99.m,289,9089⟩]

private def edgesUsed := MoreEdges.edges ++ Multi.baseEdges

private def ends8 : Combine.Row :=
  ⟨⟨1,1,1,2⟩, ⟨627003,198755,582342,1802465⟩, 2768778⟩

private def ends13 : Combine.Row :=
  ⟨⟨1,1,1,2⟩, ⟨669918,212359,622200,1727455⟩, 2762367⟩

private def auxends : List Combine.Row := [ends8, ends13]

private theorem ends_hold {n : ℕ} {pos : ℕ → ℕ}
    (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) (ht : ∀ p, pos p < 9)
    (hd : ∀ p, top n 9 p ∣ n-pos p)
    (h25 : pos 2 = pos 5) (hap : pos 2 + pos 3 = pos 7 + pos 7) :
    Combine.RowsHold (levels n) auxends := by
  have h8 : ends8.holds (levels n) := by
    simpa only [ends8, Combine.Row.holds, Combine.Row.value, levels, Quad.pack, one_mul]
      using Coincident.cut8_holds hn hn9 ht hd h25 hap
  have h13 : ends13.holds (levels n) := by
    simpa only [ends13, Combine.Row.holds, Combine.Row.value, levels, Quad.pack, one_mul]
      using Coincident.cut13_holds hn hn9 ht hd h25 hap
  exact Combine.RowsHold.cons h8 (Combine.RowsHold.cons h13 (Combine.RowsHold.nil _))

private def middle0 : Combine.Row :=
  ⟨⟨2,1,2,1⟩, ⟨673482,533721,781888,945351⟩, 2747099⟩

private def auxmiddle : List Combine.Row := [middle0]

private theorem middle_hold {n : ℕ} {pos : ℕ → ℕ}
    (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) (ht : ∀ p, pos p < 9)
    (hd : ∀ p, top n 9 p ∣ n-pos p)
    (h25 : pos 2 = pos 5) (hap : pos 3 + pos 7 = pos 2 + pos 2) :
    Combine.RowsHold (levels n) auxmiddle := by
  have h0 : middle0.holds (levels n) := by
    simpa only [middle0, Combine.Row.holds, Combine.Row.value, levels, Quad.pack, one_mul]
      using Middle.cut0_holds hn hn9 ht hd h25 hap
  exact Combine.RowsHold.cons h0 (Combine.RowsHold.nil _)

private def rows0201 : List Joint := [Nine.Rows.s2]

private theorem valid0201 : Multi.Verified rows0201 :=
  List.forall_mem_cons.mpr ⟨⟨Nine.Rows.s2_numeric, Nine.Rows.s2_common⟩,
    by simp⟩

private def tree0201 : Branch.Tree :=
  (.edge 43
   (.edge 243 .leaf
    (.edge 248 (.edge 100 (.edge 21 .leaf .leaf) .leaf)
     (.edge 51
      (.edge 21 (.edge 40 .leaf (.edge 36 (.edge 22 .leaf .leaf) (.combine 0 2 [(81,3),(63,5)])))
       (.edge 13
        (.edge 36
         (.edge 56
          (.edge 22 (.edge 102 .leaf .leaf) (.edge 35 .leaf (.edge 152 .leaf (.combine 0 2 [(81,3),(63,5)]))))
          (.edge 22
           (.edge 102 (.edge 9 (.combine 0 2 [(81,3),(63,5)]) (.combine 0 2 [(81,3),(63,5)])) .leaf) (.edge 9 (.combine 0 2 [(81,3),(63,5)]) (.combine 0 2 [(81,3),(63,5)]))))
         (.edge 56
          (.edge 35 (.combine 0 2 [(81,3),(63,5)]) (.edge 152 (.combine 0 2 [(81,3),(63,5)]) (.combine 0 2 [(81,3),(63,5)]))) (.edge 9 (.combine 0 2 [(81,3),(63,5)]) (.combine 0 2 [(81,3),(63,5)])))) .leaf))
      (.edge 52
       (.edge 13
        (.edge 36
         (.edge 22
          (.edge 102
           (.edge 9 (.edge 56 .leaf (.combine 0 2 [(81,3),(63,5)])) (.combine 0 2 [(81,3),(63,5)])) .leaf)
          (.edge 9 (.edge 56 (.combine 0 2 [(81,3),(63,5)]) (.combine 0 2 [(81,3),(63,5)])) (.combine 0 2 [(81,3),(63,5)])))
         (.edge 14
          (.edge 53 (.edge 56 (.combine 0 2 [(81,3),(63,5)]) (.combine 0 2 [(81,3),(63,5)]))
           (.edge 56 (.combine 0 2 [(81,3),(63,5)]) (.edge 54 (.combine 0 2 [(81,3),(63,5)]) (.combine 0 2 [(81,3),(63,5)]))))
          (.edge 9
           (.edge 53 (.edge 56 (.combine 0 2 [(81,3),(63,5)]) (.combine 0 2 [(81,3),(63,5)])) (.edge 56 (.combine 0 2 [(81,3),(63,5)]) (.combine 0 2 [(81,3),(63,5)]))) (.edge 53 (.combine 0 2 [(81,3),(63,5)]) (.combine 0 2 [(81,3),(63,5)]))))) .leaf)
       (.edge 54
        (.edge 12
         (.edge 32 (.combine 0 2 [(81,3),(63,5)]) (.edge 56 (.combine 0 2 [(81,3),(63,5)]) (.combine 0 2 [(81,3),(63,5)])))
         (.edge 33 (.edge 32 (.combine 0 2 [(81,3),(63,5)]) .leaf) (.edge 32 (.cut 6 ⟨574541,212359,301255,837106⟩ .leaf .leaf .leaf .leaf) .leaf))) (.edge 13 (.edge 14 .leaf .leaf) .leaf)))))) .leaf)

private theorem checked0201 :
    Branch.checkWith profiles rows0201 ⟨0,2,0,1⟩ edgesUsed auxends tree0201 = true := by
  decide +kernel

private def rows2021 : List Joint := [Nine.Rows.s2]

private theorem valid2021 : Multi.Verified rows2021 :=
  List.forall_mem_cons.mpr ⟨⟨Nine.Rows.s2_numeric, Nine.Rows.s2_common⟩,
    by simp⟩

private def tree2021 : Branch.Tree :=
  (.edge 43
   (.edge 243 .leaf
    (.edge 248 (.edge 100 .leaf .leaf)
     (.edge 51 (.edge 21 .leaf (.edge 13 .leaf .leaf))
      (.edge 52 (.edge 13 (.edge 36 .leaf (.edge 14 .leaf .leaf)) .leaf)
       (.edge 54
        (.edge 12 (.edge 32 (.combine 0 2 [(57,3),(63,5)]) .leaf)
         (.edge 33 .leaf (.edge 32 (.cut 6 ⟨574541,212359,301255,837106⟩ .leaf .leaf .leaf .leaf) .leaf))) (.edge 13 .leaf .leaf)))))) .leaf)

private theorem checked2021 :
    Branch.checkWith profiles rows2021 ⟨2,0,2,1⟩ edgesUsed auxends tree2021 = true := by
  decide +kernel

private def rows1012 : List Joint := [Nine.Rows.p3, Nine.Rows.u16]

private theorem valid1012 : Multi.Verified rows1012 :=
  List.forall_mem_cons.mpr ⟨⟨Nine.Rows.p3_numeric, Nine.Rows.p3_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.u16_numeric, Nine.Rows.u16_common⟩,
    by simp⟩⟩

private def tree1012 : Branch.Tree :=
  (.edge 43
   (.edge 243 .leaf
    (.edge 248 (.edge 100 (.edge 21 (.edge 40 .leaf .leaf) .leaf) .leaf)
     (.edge 51
      (.edge 21
       (.edge 40
        (.edge 23 (.cut 6 ⟨336741,533721,311669,916558⟩ .leaf .leaf .leaf .leaf) (.cut 6 ⟨336741,533721,340258,859380⟩ .leaf .leaf .leaf .leaf))
        (.edge 36
         (.edge 22 (.edge 102 (.cut 6 ⟨336741,533721,380973,777950⟩ .leaf .leaf .leaf .leaf) .leaf) (.cut 6 ⟨336741,533721,377816,784264⟩ .leaf .leaf .leaf .leaf)) (.cut 6 ⟨336741,533721,376413,787070⟩ .leaf .leaf .leaf .leaf)))
       (.edge 13
        (.edge 36
         (.edge 56
          (.edge 22
           (.edge 102
            (.edge 35 (.cut 6 ⟨336741,533721,385629,768638⟩ .leaf .leaf .leaf .leaf) (.edge 152 (.cut 6 ⟨336741,533721,387328,765240⟩ .leaf .leaf .leaf .leaf) .leaf)) .leaf)
           (.edge 35 (.cut 6 ⟨336741,533721,382473,774950⟩ .leaf .leaf .leaf .leaf)
            (.edge 152 (.cut 6 ⟨336741,533721,384171,771554⟩ .leaf .leaf .leaf .leaf) (.cut 6 ⟨336741,533721,386701,766494⟩ .leaf .leaf .leaf .leaf)))) .leaf)
         (.edge 56
          (.edge 35 (.cut 6 ⟨336741,533721,381070,777756⟩ .leaf .leaf .leaf .leaf)
           (.edge 152 (.cut 6 ⟨336741,533721,382769,774358⟩ .leaf .leaf .leaf .leaf) (.cut 6 ⟨336741,533721,385298,769300⟩ .leaf .leaf .leaf .leaf)))
          (.edge 9 (.cut 6 ⟨336741,533721,387482,764932⟩ .leaf .leaf .leaf .leaf) (.cut 5 ⟨577325,818295,0,809449⟩ .leaf .leaf .leaf .leaf)))) .leaf))
      (.edge 52
       (.edge 13
        (.edge 36
         (.edge 22 .leaf
          (.edge 9 (.edge 56 (.cut 6 ⟨336741,533721,387381,765134⟩ .leaf .leaf .leaf .leaf) .leaf) .leaf))
         (.edge 14
          (.edge 53
           (.edge 56 (.cut 6 ⟨336741,533721,385979,767938⟩ .leaf .leaf .leaf .leaf) (.cut 6 ⟨336741,533721,387482,764932⟩ .leaf .leaf .leaf .leaf))
           (.edge 56 (.cut 6 ⟨336741,533721,383110,773676⟩ .leaf .leaf .leaf .leaf)
            (.edge 54 (.cut 6 ⟨336741,533721,384613,770670⟩ .leaf .leaf .leaf .leaf) (.cut 6 ⟨336741,533721,384613,770670⟩ .leaf .leaf .leaf .leaf))))
          (.edge 9
           (.edge 53
            (.edge 56 (.cut 6 ⟨336741,533721,385979,767938⟩ .leaf .leaf .leaf .leaf) (.cut 6 ⟨336741,533721,387482,764932⟩ .leaf .leaf .leaf .leaf))
            (.edge 56 (.cut 6 ⟨336741,533721,383110,773676⟩ .leaf .leaf .leaf .leaf) (.cut 6 ⟨336741,533721,384613,770670⟩ .leaf .leaf .leaf .leaf)))
           (.edge 53 (.cut 5 ⟨577325,818295,0,809449⟩ .leaf .leaf .leaf .leaf) (.cut 5 ⟨576063,822081,0,808187⟩ .leaf .leaf .leaf .leaf))))) .leaf)
       (.edge 54
        (.edge 12
         (.edge 32 (.cut 6 ⟨336741,533721,362343,815210⟩ .leaf .leaf .leaf .leaf)
          (.edge 56 (.cut 6 ⟨336741,533721,362343,815210⟩ .leaf .leaf .leaf .leaf) (.cut 6 ⟨336741,533721,363846,812204⟩ .leaf .leaf .leaf .leaf)))
         (.edge 33 (.edge 32 (.cut 5 ⟨548358,874758,0,810920⟩ .leaf .leaf .leaf .leaf) .leaf) (.edge 32 (.cut 4 ⟨548497,903687,0,811059⟩ .leaf .leaf .leaf .leaf) .leaf)))
        (.edge 13
         (.edge 14
          (.edge 56 (.cut 6 ⟨336741,533721,362343,815210⟩ .leaf .leaf .leaf .leaf) (.cut 6 ⟨336741,533721,363846,812204⟩ .leaf .leaf .leaf .leaf))
          (.edge 9 (.edge 56 .leaf (.cut 6 ⟨336741,533721,363846,812204⟩ .leaf .leaf .leaf .leaf)) .leaf)) .leaf)))))) .leaf)

private theorem checked1012 :
    Branch.checkWith profiles rows1012 ⟨1,0,1,2⟩ edgesUsed auxmiddle tree1012 = true := by
  decide +kernel

private def rows1210 : List Joint := [Nine.Rows.u16]

private theorem valid1210 : Multi.Verified rows1210 :=
  List.forall_mem_cons.mpr ⟨⟨Nine.Rows.u16_numeric, Nine.Rows.u16_common⟩,
    by simp⟩

private def tree1210 : Branch.Tree :=
  (.edge 43
   (.edge 243 .leaf
    (.edge 248 (.edge 100 (.edge 21 (.edge 40 .leaf .leaf) .leaf) .leaf)
     (.edge 51
      (.edge 21
       (.edge 40
        (.edge 23 (.cut 5 ⟨336741,533721,311669,916558⟩ .leaf .leaf .leaf .leaf) (.cut 5 ⟨336741,533721,340258,859380⟩ .leaf .leaf .leaf .leaf))
        (.edge 36
         (.edge 22 (.edge 102 (.cut 5 ⟨336741,533721,380973,777950⟩ .leaf .leaf .leaf .leaf) .leaf) (.cut 5 ⟨336741,533721,377816,784264⟩ .leaf .leaf .leaf .leaf)) (.cut 5 ⟨336741,533721,376413,787070⟩ .leaf .leaf .leaf .leaf)))
       (.edge 13
        (.edge 36
         (.edge 56
          (.edge 22
           (.edge 102
            (.edge 35 (.cut 5 ⟨336741,533721,385629,768638⟩ .leaf .leaf .leaf .leaf)
             (.edge 152 (.cut 5 ⟨336741,533721,387328,765240⟩ .leaf .leaf .leaf .leaf) (.cut 5 ⟨336741,533721,389858,760180⟩ .leaf .leaf .leaf .leaf))) .leaf)
           (.edge 35 (.cut 5 ⟨336741,533721,382473,774950⟩ .leaf .leaf .leaf .leaf)
            (.edge 152 (.cut 5 ⟨336741,533721,384171,771554⟩ .leaf .leaf .leaf .leaf) (.cut 5 ⟨336741,533721,386701,766494⟩ .leaf .leaf .leaf .leaf))))
          (.edge 22 .leaf
           (.edge 9 (.cut 4 ⟨577418,805388,0,822170⟩ .leaf .leaf .leaf .leaf) (.cut 4 ⟨583325,800295,0,815449⟩ .leaf .leaf .leaf .leaf))))
         (.edge 56
          (.edge 35 (.cut 5 ⟨336741,533721,381070,777756⟩ .leaf .leaf .leaf .leaf)
           (.edge 152 (.cut 5 ⟨336741,533721,382769,774358⟩ .leaf .leaf .leaf .leaf) (.cut 5 ⟨336741,533721,385298,769300⟩ .leaf .leaf .leaf .leaf)))
          (.edge 9 (.cut 5 ⟨336741,533721,387482,764932⟩ .leaf .leaf .leaf .leaf) (.cut 4 ⟨577325,818295,0,809449⟩ .leaf .leaf .leaf .leaf)))) .leaf))
      (.edge 52
       (.edge 13
        (.edge 36
         (.edge 22 .leaf
          (.edge 9
           (.edge 56 (.cut 5 ⟨336741,533721,387381,765134⟩ .leaf .leaf .leaf .leaf) (.cut 4 ⟨577418,805388,0,822170⟩ .leaf .leaf .leaf .leaf)) (.cut 4 ⟨583325,800295,0,815449⟩ .leaf .leaf .leaf .leaf)))
         (.edge 14
          (.edge 53
           (.edge 56 (.cut 5 ⟨336741,533721,385979,767938⟩ .leaf .leaf .leaf .leaf) (.cut 5 ⟨336741,533721,387482,764932⟩ .leaf .leaf .leaf .leaf))
           (.edge 56 (.cut 5 ⟨336741,533721,383110,773676⟩ .leaf .leaf .leaf .leaf)
            (.edge 54 (.cut 5 ⟨336741,533721,384613,770670⟩ .leaf .leaf .leaf .leaf) (.cut 5 ⟨336741,533721,384613,770670⟩ .leaf .leaf .leaf .leaf))))
          (.edge 9
           (.edge 53
            (.edge 56 (.cut 5 ⟨336741,533721,385979,767938⟩ .leaf .leaf .leaf .leaf) (.cut 5 ⟨336741,533721,387482,764932⟩ .leaf .leaf .leaf .leaf))
            (.edge 56 (.cut 5 ⟨336741,533721,383110,773676⟩ .leaf .leaf .leaf .leaf) (.cut 5 ⟨336741,533721,384613,770670⟩ .leaf .leaf .leaf .leaf)))
           (.edge 53 (.cut 4 ⟨577325,818295,0,809449⟩ .leaf .leaf .leaf .leaf) (.cut 4 ⟨576063,822081,0,808187⟩ .leaf .leaf .leaf .leaf))))) .leaf)
       (.edge 54
        (.edge 12
         (.edge 32 (.cut 5 ⟨336741,533721,362343,815210⟩ .leaf .leaf .leaf .leaf)
          (.edge 56 (.cut 5 ⟨336741,533721,362343,815210⟩ .leaf .leaf .leaf .leaf) (.cut 5 ⟨336741,533721,363846,812204⟩ .leaf .leaf .leaf .leaf))) (.edge 33 .leaf .leaf))
        (.edge 13
         (.edge 14
          (.edge 56 (.cut 5 ⟨336741,533721,362343,815210⟩ .leaf .leaf .leaf .leaf) (.cut 5 ⟨336741,533721,363846,812204⟩ .leaf .leaf .leaf .leaf)) (.edge 9 (.edge 56 .leaf .leaf) .leaf)) .leaf)))))) .leaf)

private theorem checked1210 :
    Branch.checkWith profiles rows1210 ⟨1,2,1,0⟩ edgesUsed auxmiddle tree1210 = true := by
  decide +kernel

def remaining20 : List Quad := [
  ⟨0,1,3,2⟩, ⟨0,2,1,3⟩, ⟨0,2,3,1⟩, ⟨0,3,1,2⟩, ⟨0,3,2,1⟩,
  ⟨1,0,2,3⟩, ⟨1,2,0,3⟩, ⟨1,3,0,2⟩, ⟨1,3,2,0⟩, ⟨2,0,1,3⟩,
  ⟨2,0,3,1⟩, ⟨2,0,4,1⟩, ⟨2,1,3,0⟩, ⟨2,3,1,0⟩, ⟨3,0,2,1⟩,
  ⟨3,1,0,2⟩, ⟨3,1,2,0⟩, ⟨3,2,0,1⟩, ⟨3,2,1,0⟩, ⟨4,0,2,1⟩]

theorem remaining20_length : remaining20.length = 20 := by decide +kernel

theorem remaining20_nodup : remaining20.Nodup := by decide +kernel

theorem remaining20_subset {q : Quad} (hq : q ∈ remaining20) : q ∈ remaining24 := by
  have h : ∀ p ∈ remaining20, p ∈ remaining24 := by decide +kernel
  exact h q hq

theorem remaining20_distinct {q : Quad} (hq : q ∈ remaining20) : q.a ≠ q.c := by
  have h : ∀ p ∈ remaining20, p.a ≠ p.c := by decide +kernel
  exact h q hq

theorem mem_remaining20 {n j : ℕ} (hij : 9 < j) (hj : j ≤ n/2) {pos : ℕ → ℕ}
    (ht : ∀ p, pos p < 9) (hd : ∀ p, top n 9 p ∣ n-pos p)
    (hbad : ¬∃ q : ℕ, q.Prime ∧ 9 ≤ q ∧ q ∣ Nat.gcd (n.choose 9) (n.choose j))
    (hr : NineRestrictions n) : Quad.pack pos ∈ remaining20 := by
  have hn14 : 14 ≤ n := by omega
  have hn9 : 9 ≤ n := le_trans (by decide) hn14
  have hfs : ∀ f ∈ profiles, f.bound n pos :=
    List.forall_mem_cons.mpr ⟨P54.bound hij hj ht hd hbad,
      List.forall_mem_cons.mpr ⟨P99.bound hij hj ht hd hbad, by simp⟩⟩
  have he : Holds n edgesUsed :=
    holds_append (MoreEdges.verified hr.1 hn14) (Multi.baseEdges_hold hr.1 hn14)
  have hc : ∀ p ∈ remaining24,
      p ≠ ⟨0,2,0,1⟩ → p ≠ ⟨2,0,2,1⟩ → p ≠ ⟨1,0,1,2⟩ → p ≠ ⟨1,2,1,0⟩ →
      p ∈ remaining20 := by decide +kernel
  apply hc _ (mem_remaining24 hij hj ht hd hbad hr)
  · intro hp
    have h25 : pos 2 = pos 5 :=
      (show pos 2 = 0 from congrArg Quad.a hp).trans
        (show pos 5 = 0 from congrArg Quad.c hp).symm
    have hap : pos 2 + pos 3 = pos 7 + pos 7 := by
      change (Quad.pack pos).a + (Quad.pack pos).b = (Quad.pack pos).d + (Quad.pack pos).d
      rw [hp]
      decide
    exact Branch.excludeWith hn14 ht hd hr hfs valid0201 he
      (ends_hold hr.1 hn9 ht hd h25 hap) checked0201 hp
  · intro hp
    have h25 : pos 2 = pos 5 :=
      (show pos 2 = 2 from congrArg Quad.a hp).trans
        (show pos 5 = 2 from congrArg Quad.c hp).symm
    have hap : pos 2 + pos 3 = pos 7 + pos 7 := by
      change (Quad.pack pos).a + (Quad.pack pos).b = (Quad.pack pos).d + (Quad.pack pos).d
      rw [hp]
      decide
    exact Branch.excludeWith hn14 ht hd hr hfs valid2021 he
      (ends_hold hr.1 hn9 ht hd h25 hap) checked2021 hp
  · intro hp
    have h25 : pos 2 = pos 5 :=
      (show pos 2 = 1 from congrArg Quad.a hp).trans
        (show pos 5 = 1 from congrArg Quad.c hp).symm
    have hap : pos 3 + pos 7 = pos 2 + pos 2 := by
      change (Quad.pack pos).b + (Quad.pack pos).d = (Quad.pack pos).a + (Quad.pack pos).a
      rw [hp]
      decide
    exact Branch.excludeWith hn14 ht hd hr hfs valid1012 he
      (middle_hold hr.1 hn9 ht hd h25 hap) checked1012 hp
  · intro hp
    have h25 : pos 2 = pos 5 :=
      (show pos 2 = 1 from congrArg Quad.a hp).trans
        (show pos 5 = 1 from congrArg Quad.c hp).symm
    have hap : pos 3 + pos 7 = pos 2 + pos 2 := by
      change (Quad.pack pos).b + (Quad.pack pos).d = (Quad.pack pos).a + (Quad.pack pos).a
      rw [hp]
      decide
    exact Branch.excludeWith hn14 ht hd hr hfs valid1210 he
      (middle_hold hr.1 hn9 ht hd h25 hap) checked1210 hp

end Erdos699.Peaks.Nine.Portfolio
