module

public import Erdos699.NineMulti
public import Erdos699.NinePoly99
public import Erdos699.NineMoreEdges
public import Erdos699.NineMoreRows

/-!
# Sixteen exclusions using two polynomial estimates

The inequalities on the peaks come from 34 additional pair bounds,
the existing bounds for both columns, and 17 position-dependent
joint rows. Each leaf may choose the polynomial and row separately
for each of the sixteen position tuples.
-/

@[expose] public section
namespace Erdos699.Peaks.Nine.Portfolio
open Slots Fourteen

set_option exponentiation.threshold 1000000000
set_option maxRecDepth 16000
set_option maxHeartbeats 12000000

private def profiles : List Multi.Profile :=
  [⟨P54.m,181,5187⟩, ⟨P99.m,289,9089⟩]

private def joints : List Joint := [
  Nine.Rows.p1, Nine.Rows.p3, Nine.Rows.p4, Nine.Rows.p6,
  Nine.Rows.p9, Nine.Rows.s1, Nine.Rows.s2, Nine.Rows.s4,
  Nine.Rows.s5, Nine.Rows.s7, Nine.Rows.u1, Nine.Rows.u2,
  Nine.Rows.u3, Nine.Rows.u4, Nine.Rows.u5, Nine.Rows.u6,
  Nine.Rows.u7]

private theorem verified : Multi.Verified joints :=
  List.forall_mem_cons.mpr ⟨⟨Nine.Rows.p1_numeric, Nine.Rows.p1_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.p3_numeric, Nine.Rows.p3_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.p4_numeric, Nine.Rows.p4_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.p6_numeric, Nine.Rows.p6_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.p9_numeric, Nine.Rows.p9_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.s1_numeric, Nine.Rows.s1_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.s2_numeric, Nine.Rows.s2_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.s4_numeric, Nine.Rows.s4_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.s5_numeric, Nine.Rows.s5_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.s7_numeric, Nine.Rows.s7_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.u1_numeric, Nine.Rows.u1_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.u2_numeric, Nine.Rows.u2_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.u3_numeric, Nine.Rows.u3_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.u4_numeric, Nine.Rows.u4_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.u5_numeric, Nine.Rows.u5_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.u6_numeric, Nine.Rows.u6_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.u7_numeric, Nine.Rows.u7_common⟩,
    by simp⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def removed : List Quad := [
  ⟨0,1,2,3⟩, ⟨0,1,4,2⟩, ⟨0,1,5,2⟩, ⟨0,2,1,4⟩, ⟨0,4,1,2⟩, ⟨0,4,2,1⟩,
  ⟨1,0,2,4⟩, ⟨1,4,0,2⟩, ⟨2,0,5,1⟩, ⟨2,1,0,3⟩, ⟨2,1,2,0⟩, ⟨2,1,4,0⟩,
  ⟨2,3,0,1⟩, ⟨4,0,1,2⟩, ⟨4,1,2,0⟩, ⟨5,0,2,1⟩]

private def edgeList := MoreEdges.edges ++ Multi.baseEdges

private def multiTreeBranch39 : Tree :=
  (.split 22 (.split 102 .leaf .leaf) .leaf)

private def multiTreeBranch60 : Tree :=
  (.split 248 (.split 100 (.split 21 (.split 40 .leaf (.split 102 .leaf .leaf))
    (.split 102 (.split 3 .leaf .leaf)
    (.split 3 (.split 24 (.split 26 .leaf .leaf) .leaf) .leaf)))
    (.split 49 (.split 3 (.split 131 (.split 172 .leaf (.split 25 .leaf .leaf)) .leaf) .leaf)
    (.split 48 (.split 3 (.split 15 (.split 151 .leaf .leaf) (.split 16 .leaf .leaf))
    (.split 151 .leaf .leaf))
    (.split 3 .leaf .leaf))))
    (.split 51 (.split 21 (.split 40 (.split 23 .leaf .leaf) (.split 36 multiTreeBranch39 .leaf))
    (.split 13 (.split 36 (.split 56 (.split 22 .leaf .leaf) multiTreeBranch39) (.split 56 .leaf .leaf))
    (.split 3 (.split 56 .leaf .leaf) .leaf)))
    (.split 52 (.split 13 (.split 36 (.split 22 (.split 102 .leaf .leaf) (.split 9 .leaf .leaf))
    (.split 14 (.split 53 .leaf .leaf) (.split 9 .leaf (.split 53 .leaf .leaf))))
    (.split 3 .leaf .leaf))
    (.split 54 (.split 12 .leaf .leaf) .leaf))))

private def multiTreeBranch69 : Tree :=
  (.split 10 (.split 28 .leaf .leaf) .leaf)

private def multiTreeBranch120 : Tree :=
  (.split 164 (.split 62 (.split 83 (.split 66 .leaf
    (.split 19 (.split 20 (.split 161 .leaf .leaf) (.split 161 .leaf .leaf))
    (.split 161 (.split 31 .leaf .leaf) .leaf)))
    (.split 66 .leaf (.split 95 .leaf .leaf)))
    (.split 67 (.split 66 .leaf (.split 111 .leaf .leaf))
    (.split 77 (.split 167 (.split 110 .leaf .leaf) .leaf)
    (.split 29 (.split 30 .leaf .leaf)
    (.split 17 (.split 0 .leaf (.split 61 .leaf .leaf))
    (.split 61 .leaf (.split 2 .leaf .leaf)))))))
    (.split 1 (.split 67 .leaf
    (.split 6 (.split 2 .leaf .leaf)
    (.split 4 .leaf (.split 5 .leaf (.split 7 .leaf .leaf)))))
    (.split 64 .leaf .leaf)))

private def multiTreeBranch122 : Tree :=
  (.split 170 (.split 37 (.split 100 (.split 152 (.split 40 .leaf .leaf) .leaf) (.split 49 .leaf .leaf))
    (.split 250 (.split 204 (.split 57 .leaf (.split 18 (.split 27 .leaf .leaf) .leaf))
    (.split 59 (.split 11 .leaf .leaf) .leaf))
    (.split 39 (.split 57 .leaf (.split 18 multiTreeBranch69 (.split 60 .leaf .leaf)))
    (.split 57 .leaf (.split 8 (.split 158 .leaf .leaf) .leaf)))))
    (.split 180 (.split 250 (.split 211 (.split 204 (.split 27 .leaf .leaf) (.split 11 .leaf .leaf))
    (.split 60 .leaf .leaf))
    (.split 60 (.split 39 multiTreeBranch69 .leaf)
    (.split 208 (.split 8 (.split 39 .leaf .leaf) .leaf)
    (.split 66 .leaf (.split 8 (.split 58 .leaf .leaf) .leaf)))))
    multiTreeBranch120))

private def multiTree : Tree :=
  (.split 43 (.split 243 (.split 37 (.split 100 (.split 21 (.split 40 .leaf .leaf) .leaf) (.split 49 .leaf .leaf))
    (.split 45 (.split 204 (.split 57 .leaf (.split 27 .leaf (.split 211 .leaf .leaf)))
    (.split 11 .leaf .leaf))
    (.split 39 (.split 57 .leaf (.split 10 (.split 28 .leaf .leaf) (.split 18 .leaf .leaf)))
    (.split 8 (.split 57 .leaf .leaf) (.split 133 .leaf .leaf)))))
    multiTreeBranch60)
    multiTreeBranch122)

private theorem checked : Multi.check profiles joints removed edgeList multiTree = true := by
  decide +kernel

def remaining28 : List Quad := [
  ⟨0,1,0,2⟩, ⟨0,1,3,2⟩, ⟨0,2,0,1⟩, ⟨0,2,1,3⟩, ⟨0,2,3,1⟩, ⟨0,3,1,2⟩,
  ⟨0,3,2,1⟩, ⟨1,0,1,2⟩, ⟨1,0,2,3⟩, ⟨1,0,3,2⟩, ⟨1,2,0,3⟩, ⟨1,2,1,0⟩,
  ⟨1,2,3,0⟩, ⟨1,3,0,2⟩, ⟨1,3,2,0⟩, ⟨2,0,1,3⟩, ⟨2,0,2,1⟩, ⟨2,0,3,1⟩,
  ⟨2,0,4,1⟩, ⟨2,1,3,0⟩, ⟨2,3,1,0⟩, ⟨3,0,1,2⟩, ⟨3,0,2,1⟩, ⟨3,1,0,2⟩,
  ⟨3,1,2,0⟩, ⟨3,2,0,1⟩, ⟨3,2,1,0⟩, ⟨4,0,2,1⟩]

theorem remaining28_length : remaining28.length = 28 := by decide +kernel

theorem remaining28_nodup : remaining28.Nodup := by decide +kernel

theorem remaining28_bounds {q : Quad} (hq : q ∈ remaining28) :
    q.a < 5 ∧ q.b < 4 ∧ q.c < 5 ∧ q.d < 4 ∧
      q.a ≠ q.b ∧ q.a ≠ q.d ∧ q.b ≠ q.c ∧ q.b ≠ q.d ∧ q.c ≠ q.d := by
  have h : ∀ p ∈ remaining28, p.a < 5 ∧ p.b < 4 ∧ p.c < 5 ∧ p.d < 4 ∧
      p.a ≠ p.b ∧ p.a ≠ p.d ∧ p.b ≠ p.c ∧ p.b ≠ p.d ∧ p.c ≠ p.d := by decide +kernel
  exact h q hq

/-- At position four, either 2 or 5 can occur. Each determines all other slots. -/
theorem remaining28_last {q : Quad} (hq : q ∈ remaining28) (hc : q.a = 4 ∨ q.c = 4) :
    q = ⟨2,0,4,1⟩ ∨ q = ⟨4,0,2,1⟩ := by
  have h : ∀ p ∈ remaining28, (p.a = 4 ∨ p.c = 4) →
      p = ⟨2,0,4,1⟩ ∨ p = ⟨4,0,2,1⟩ := by decide +kernel
  exact h q hq hc

theorem mem_remaining28 {n j : ℕ} (hij : 9 < j) (hj : j ≤ n/2) {pos : ℕ → ℕ}
    (ht : ∀ p, pos p < 9) (hd : ∀ p, top n 9 p ∣ n-pos p)
    (hbad : ¬∃ q : ℕ, q.Prime ∧ 9 ≤ q ∧ q ∣ Nat.gcd (n.choose 9) (n.choose j))
    (hr : NineRestrictions n) : Quad.pack pos ∈ remaining28 := by
  have hn14 : 14 ≤ n := by omega
  have hfs : ∀ f ∈ profiles, f.bound n pos :=
    List.forall_mem_cons.mpr ⟨P54.bound hij hj ht hd hbad,
      List.forall_mem_cons.mpr ⟨P99.bound hij hj ht hd hbad, by simp⟩⟩
  have he : Holds n edgeList :=
    holds_append (MoreEdges.verified hr.1 hn14) (Multi.baseEdges_hold hr.1 hn14)
  have hc : ∀ p ∈ remaining44, p ∈ removed ∨ p ∈ remaining28 := by decide +kernel
  exact Multi.reduce44 hij hj ht hd hbad hr
    (Multi.exclude hn14 ht hd hr hfs verified he checked) hc

end Erdos699.Peaks.Nine.Portfolio
