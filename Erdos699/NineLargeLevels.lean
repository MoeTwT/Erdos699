module

public import Erdos699.NineCase3021

/-!
# Simultaneous lower bounds for all four peaks at index nine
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
  PairBounds.edges ++ (MoreEdges.edges ++ Multi.baseEdges)

private def joints : List Joint := [Nine.Rows.p1, Nine.Rows.p6, Nine.Rows.p7, Nine.Rows.p9, Nine.Rows.p10]

private theorem verified : Multi.Verified joints :=
  List.forall_mem_cons.mpr ⟨⟨Nine.Rows.p1_numeric, Nine.Rows.p1_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.p6_numeric, Nine.Rows.p6_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.p7_numeric, Nine.Rows.p7_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.p9_numeric, Nine.Rows.p9_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.p10_numeric, Nine.Rows.p10_common⟩,
    by simp⟩⟩⟩⟩⟩

private def tree2 : Branch.Tree :=
  (.edge 28
   (.edge 14 (.edge 160 (.edge 36 .leaf .leaf) .leaf) (.edge 102 (.edge 264 (.edge 49 .leaf .leaf) .leaf) (.edge 57 .leaf .leaf)))
   (.edge 308
    (.edge 38
     (.edge 36 (.edge 100 (.edge 83 .leaf .leaf) .leaf) (.edge 162 .leaf (.edge 31 .leaf .leaf)))
     (.edge 8
      (.edge 94 (.edge 5 (.edge 160 (.edge 46 .leaf .leaf) .leaf) .leaf) (.edge 5 (.edge 40 .leaf .leaf) .leaf)) (.edge 108 .leaf .leaf)))
    (.edge 111
     (.edge 100 (.edge 83 .leaf .leaf)
      (.edge 4 (.edge 36 .leaf (.edge 10 (.edge 33 .leaf .leaf) .leaf)) (.edge 36 .leaf .leaf)))
     (.edge 112 (.edge 4 (.edge 10 (.edge 33 .leaf .leaf) .leaf) .leaf) (.edge 72 .leaf .leaf)))))

private theorem checked2 : ∀ q ∈ remaining3,
    Branch.walkWith profiles joints q edgesUsed [] ⟨650000,1000000,1000000,1000000⟩ tree2 = true := by
  decide +kernel

private def tree3 : Branch.Tree :=
  (.edge 230
   (.edge 14 (.edge 160 (.edge 36 .leaf .leaf) (.edge 8 .leaf .leaf))
    (.edge 59 (.edge 264 (.edge 49 .leaf .leaf) .leaf) (.edge 49 .leaf (.edge 78 .leaf .leaf))))
   (.edge 48 (.edge 59 (.edge 264 .leaf .leaf) (.edge 120 (.edge 49 .leaf .leaf) .leaf))
    (.edge 2 (.edge 22 (.edge 30 .leaf .leaf) (.edge 127 .leaf (.edge 137 .leaf .leaf)))
     (.edge 61 (.edge 127 .leaf (.edge 65 .leaf (.edge 64 .leaf .leaf))) (.edge 67 .leaf (.edge 124 .leaf .leaf))))))

private theorem checked3 : ∀ q ∈ remaining3,
    Branch.walkWith profiles joints q edgesUsed [] ⟨1000000,610000,1000000,1000000⟩ tree3 = true := by
  decide +kernel

private def tree5 : Branch.Tree :=
  (.edge 103
   (.edge 111
    (.edge 81 (.edge 100 .leaf .leaf)
     (.edge 73 (.edge 37 .leaf (.edge 34 .leaf .leaf)) (.edge 63 (.edge 34 .leaf .leaf) (.edge 34 .leaf .leaf))))
    (.edge 7 (.edge 112 .leaf .leaf)
     (.edge 73 (.edge 37 .leaf .leaf) (.edge 63 (.edge 34 .leaf .leaf) (.edge 34 .leaf .leaf))))) (.edge 230 (.edge 212 .leaf (.edge 34 .leaf .leaf)) (.edge 1 .leaf .leaf)))

private theorem checked5 : ∀ q ∈ remaining3,
    Branch.walkWith profiles joints q edgesUsed [] ⟨1000000,1000000,510000,1000000⟩ tree5 = true := by
  decide +kernel

private def tree7 : Branch.Tree :=
  (.edge 103
   (.edge 28 (.edge 102 (.edge 59 .leaf .leaf) .leaf) (.edge 308 .leaf (.edge 7 .leaf .leaf)))
   (.edge 48 (.edge 310 (.edge 59 .leaf .leaf) (.edge 57 .leaf (.edge 56 .leaf .leaf)))
    (.edge 2 (.edge 22 (.edge 30 .leaf .leaf) (.edge 17 .leaf (.edge 137 .leaf .leaf))) (.edge 1 (.edge 41 .leaf .leaf) (.edge 61 .leaf .leaf)))))

private theorem checked7 : ∀ q ∈ remaining3,
    Branch.walkWith profiles joints q edgesUsed [] ⟨1000000,1000000,1000000,610000⟩ tree7 = true := by
  decide +kernel

/-- Every remaining configuration forces all four powers to be large at once. -/
theorem large_levels {n j : ℕ} (hij : 9 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 9 ≤ p ∧ p ∣ Nat.gcd (n.choose 9) (n.choose j)) :
    650000 < (levels n).a ∧ 610000 < (levels n).b ∧
    510000 < (levels n).c ∧ 610000 < (levels n).d := by
  choose pos ht hd using fun p => locate (by decide : 1 ≤ 9) n p
  have hr := nine_restrictions hij hj hbad
  have hq := mem_remaining3 hij hj ht hd hbad hr
  have hn14 : 14 ≤ n := by omega
  have hn9 : 9 ≤ n := by omega
  have hfs : ∀ f ∈ profiles, f.bound n pos :=
    List.forall_mem_cons.mpr ⟨P54.bound hij hj ht hd hbad,
      List.forall_mem_cons.mpr ⟨P99.bound hij hj ht hd hbad,
        List.forall_mem_cons.mpr ⟨P164.bound hij hj ht hd hbad, by simp⟩⟩⟩
  have he : Holds n edgesUsed :=
    holds_append (PairBounds.verified hr.1 hn14) <|
      holds_append (MoreEdges.verified hr.1 hn14) (Multi.baseEdges_hold hr.1 hn14)
  have hf : ∀ f ∈ profiles, f.lower (Quad.pack pos) ≤
      ((Quad.pack pos).map f.m).dot (levels n) :=
    fun f h => Multi.Profile.lower_le hr.1 hn9 (hfs f h)
  have hs := Multi.rows_hold hn9 ht hd hr verified
  obtain ⟨ha,hb,hc,hd'⟩ := levels_max hn9
  refine ⟨?_,?_,?_,?_⟩
  · by_contra! h
    exact Branch.walkWith_sound hf hs he (Combine.RowsHold.nil _)
      (U := ⟨650000,1000000,1000000,1000000⟩) (by unfold Quad.LE; dsimp at *; omega) (checked2 _ hq)
  · by_contra! h
    exact Branch.walkWith_sound hf hs he (Combine.RowsHold.nil _)
      (U := ⟨1000000,610000,1000000,1000000⟩) (by unfold Quad.LE; dsimp at *; omega) (checked3 _ hq)
  · by_contra! h
    exact Branch.walkWith_sound hf hs he (Combine.RowsHold.nil _)
      (U := ⟨1000000,1000000,510000,1000000⟩) (by unfold Quad.LE; dsimp at *; omega) (checked5 _ hq)
  · by_contra! h
    exact Branch.walkWith_sound hf hs he (Combine.RowsHold.nil _)
      (U := ⟨1000000,1000000,1000000,610000⟩) (by unfold Quad.LE; dsimp at *; omega) (checked7 _ hq)

end Erdos699.Peaks.Nine.Portfolio
