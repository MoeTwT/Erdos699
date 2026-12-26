module

public import Erdos699.NineBranch

/-!
# Four further position exclusions using capped sums

A violated row at a lower corner excludes the whole upper orthant.
The remaining points are covered by at most four children. A direct
polynomial estimate or the weighted decrease test closes each leaf.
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
  Nine.Rows.p1, Nine.Rows.p2, Nine.Rows.p3, Nine.Rows.p5,
  Nine.Rows.p7, Nine.Rows.u2, Nine.Rows.u3, Nine.Rows.u4,
  Nine.Rows.u8, Nine.Rows.u9, Nine.Rows.u10, Nine.Rows.u11,
  Nine.Rows.u12, Nine.Rows.u13, Nine.Rows.u14, Nine.Rows.u15,
  Nine.Rows.u16]

private theorem verified : Multi.Verified joints :=
  List.forall_mem_cons.mpr ⟨⟨Nine.Rows.p1_numeric, Nine.Rows.p1_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.p2_numeric, Nine.Rows.p2_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.p3_numeric, Nine.Rows.p3_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.p5_numeric, Nine.Rows.p5_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.p7_numeric, Nine.Rows.p7_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.u2_numeric, Nine.Rows.u2_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.u3_numeric, Nine.Rows.u3_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.u4_numeric, Nine.Rows.u4_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.u8_numeric, Nine.Rows.u8_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.u9_numeric, Nine.Rows.u9_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.u10_numeric, Nine.Rows.u10_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.u11_numeric, Nine.Rows.u11_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.u12_numeric, Nine.Rows.u12_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.u13_numeric, Nine.Rows.u13_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.u14_numeric, Nine.Rows.u14_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.u15_numeric, Nine.Rows.u15_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.u16_numeric, Nine.Rows.u16_common⟩,
    by simp⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def edgeList := MoreEdges.edges ++ Multi.baseEdges

private def case0102 : Branch.Tree :=
  (.edge 43
    (.edge 243 .leaf
    (.edge 248 (.edge 100 (.edge 21 (.edge 40 .leaf .leaf) .leaf) .leaf)
    (.edge 51
    (.edge 21 (.edge 40 .leaf (.edge 36 .leaf .leaf))
    (.edge 13
    (.edge 36
    (.edge 56 .leaf
    (.edge 22 (.edge 102 (.edge 9 .leaf (.cut 4 ⟨519864,726866,0,751989⟩ .leaf .leaf .leaf .leaf)) .leaf) (.edge 9 .leaf (.cut 4 ⟨515744,730987,0,747867⟩ .leaf .leaf .leaf .leaf))))
    (.edge 56 .leaf
    (.edge 9 (.cut 4 ⟨509429,730987,0,754182⟩ .leaf .leaf .leaf .leaf) (.cut 4 ⟨515744,730987,0,747867⟩ .leaf .leaf .leaf .leaf)))) .leaf))
    (.edge 52
    (.edge 13
    (.edge 36
    (.edge 22 (.edge 102 (.edge 9 .leaf (.cut 4 ⟨519864,726866,0,751989⟩ .leaf .leaf .leaf .leaf)) .leaf) (.edge 9 .leaf (.cut 4 ⟨515744,730987,0,747867⟩ .leaf .leaf .leaf .leaf)))
    (.edge 14
    (.edge 53 (.edge 56 .leaf (.cut 4 ⟨509429,730987,0,754182⟩ .leaf .leaf .leaf .leaf))
    (.edge 56 .leaf
    (.edge 54 (.cut 4 ⟨507414,730987,0,756197⟩ .leaf .leaf .leaf .leaf) (.cut 4 ⟨509429,730987,0,754182⟩ .leaf .leaf .leaf .leaf))))
    (.edge 9
    (.edge 53 (.edge 56 .leaf (.cut 4 ⟨509429,730987,0,754182⟩ .leaf .leaf .leaf .leaf)) (.edge 56 .leaf (.cut 4 ⟨509429,730987,0,754182⟩ .leaf .leaf .leaf .leaf)))
    (.edge 53 (.cut 4 ⟨515744,730987,0,747867⟩ .leaf .leaf .leaf .leaf) (.cut 4 ⟨515744,730987,0,747867⟩ .leaf .leaf .leaf .leaf))))) .leaf) (.edge 54 (.edge 12 .leaf .leaf) (.edge 13 .leaf .leaf)))))) .leaf)

private theorem case0102_checked :
    Branch.check profiles joints ⟨0,1,0,2⟩ edgeList case0102 = true := by decide +kernel

private def case1032 : Branch.Tree :=
  (.edge 43
    (.edge 243 (.edge 37 .leaf (.edge 45 .leaf (.edge 39 .leaf .leaf)))
    (.edge 248 (.edge 100 (.edge 21 .leaf (.edge 102 .leaf .leaf)) (.edge 49 .leaf (.edge 48 .leaf .leaf)))
    (.edge 51
    (.edge 21
    (.edge 40 (.edge 23 .leaf .leaf)
    (.edge 36 (.edge 22 .leaf (.cut 12 ⟨506894,0,436563,843012⟩ .leaf .leaf .leaf .leaf)) (.cut 12 ⟨506894,0,433757,844415⟩ .leaf .leaf .leaf .leaf)))
    (.edge 13
    (.edge 36 (.edge 56 (.edge 22 .leaf .leaf) .leaf)
    (.edge 56
    (.edge 35 (.cut 12 ⟨506894,0,443071,839758⟩ .leaf .leaf .leaf .leaf) (.edge 152 (.cut 12 ⟨506894,0,446469,838059⟩ .leaf .leaf .leaf .leaf) .leaf)) .leaf)) (.edge 3 .leaf .leaf)))
    (.edge 52 (.edge 13 (.edge 36 .leaf (.edge 14 (.edge 53 .leaf .leaf) .leaf)) .leaf) (.edge 54 (.edge 12 .leaf .leaf) .leaf)))))
    (.edge 170 (.edge 37 .leaf (.edge 250 .leaf (.edge 39 .leaf .leaf))) (.edge 180 (.edge 250 .leaf .leaf) (.edge 164 .leaf (.edge 1 .leaf .leaf)))))

private theorem case1032_checked :
    Branch.check profiles joints ⟨1,0,3,2⟩ edgeList case1032 = true := by decide +kernel

private def case1230 : Branch.Tree :=
  (.edge 43
    (.edge 243
    (.edge 37 (.edge 100 (.edge 21 (.edge 40 .leaf (.edge 102 .leaf .leaf)) .leaf) .leaf) (.edge 45 (.edge 204 .leaf .leaf) (.edge 39 .leaf .leaf)))
    (.edge 248
    (.edge 100
    (.edge 21
    (.edge 40 (.edge 23 .leaf .leaf)
    (.edge 102
    (.cut 11 ⟨581260,781241,0,838633⟩
    (.cut 11 ⟨562977,817807,0,838633⟩ .leaf (.cut 11 ⟨569071,805619,0,838633⟩ .leaf .leaf .leaf .leaf) .leaf .leaf) .leaf .leaf .leaf) .leaf)) (.edge 102 (.edge 3 (.edge 56 .leaf .leaf) .leaf) .leaf)) (.edge 49 .leaf (.edge 48 .leaf .leaf)))
    (.edge 51
    (.edge 21
    (.edge 40 (.edge 23 .leaf .leaf)
    (.edge 36
    (.edge 22 (.edge 102 (.cut 11 ⟨567920,807921,0,838633⟩ .leaf .leaf .leaf .leaf) .leaf) (.cut 11 ⟨564597,814567,0,838633⟩ .leaf .leaf .leaf .leaf))
    (.cut 9 ⟨578979,852950,379647,0⟩
    (.cut 8 ⟨537541,868645,360706,0⟩ .leaf (.cut 11 ⟨551365,841031,0,838633⟩ .leaf .leaf .leaf .leaf) .leaf .leaf)
    (.cut 11 ⟨575641,792479,0,838633⟩ (.cut 11 ⟨555484,832793,0,838633⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf) .leaf .leaf)))
    (.edge 13
    (.edge 36
    (.edge 56
    (.edge 22
    (.edge 102
    (.edge 35 (.cut 11 ⟨568577,806607,0,838633⟩ .leaf .leaf .leaf .leaf) (.edge 152 (.cut 11 ⟨569580,804601,0,838633⟩ .leaf .leaf .leaf .leaf) .leaf)) .leaf) (.edge 35 (.cut 11 ⟨565254,813253,0,838633⟩ .leaf .leaf .leaf .leaf) .leaf)) .leaf)
    (.edge 56
    (.edge 35 (.cut 9 ⟨580293,852293,379647,0⟩ .leaf .leaf .leaf .leaf) (.edge 152 (.cut 10 ⟨582195,851187,379234,0⟩ .leaf .leaf .leaf .leaf) .leaf)) .leaf)) (.edge 3 (.edge 56 (.edge 102 .leaf .leaf) .leaf) .leaf)))
    (.edge 52 (.edge 13 (.edge 36 (.edge 22 .leaf .leaf) .leaf) (.edge 3 (.edge 102 .leaf .leaf) .leaf)) .leaf))))
    (.edge 170
    (.edge 37 (.edge 100 (.edge 152 (.edge 40 .leaf .leaf) .leaf) .leaf) (.edge 250 (.edge 204 (.edge 57 .leaf .leaf) .leaf) (.edge 39 .leaf .leaf)))
    (.edge 180 (.edge 250 (.edge 211 (.edge 204 .leaf .leaf) .leaf) .leaf) (.edge 164 .leaf (.edge 1 .leaf .leaf)))))

private theorem case1230_checked :
    Branch.check profiles joints ⟨1,2,3,0⟩ edgeList case1230 = true := by decide +kernel

private def case3012 : Branch.Tree :=
  (.edge 43
    (.edge 243
    (.edge 37 .leaf
    (.edge 45 (.edge 204 .leaf (.edge 11 .leaf .leaf)) (.edge 39 (.edge 57 .leaf .leaf) (.edge 8 .leaf .leaf))))
    (.edge 248 (.edge 100 (.edge 21 .leaf .leaf) (.edge 49 .leaf (.edge 48 .leaf .leaf)))
    (.edge 51
    (.edge 21 (.edge 40 .leaf (.edge 36 .leaf .leaf))
    (.edge 13
    (.edge 36 .leaf
    (.edge 56 (.edge 35 (.cut 9 ⟨506894,0,443071,839758⟩ .leaf .leaf .leaf .leaf) .leaf) (.edge 9 .leaf (.cut 9 ⟨506894,0,456981,832803⟩ .leaf .leaf .leaf .leaf)))) .leaf))
    (.edge 52
    (.edge 13
    (.edge 36 .leaf
    (.edge 14
    (.edge 53 .leaf
    (.edge 56 (.cut 9 ⟨506894,0,447151,837718⟩ .leaf .leaf .leaf .leaf)
    (.edge 54 (.cut 9 ⟨506894,0,450157,836215⟩ .leaf .leaf .leaf .leaf) (.cut 9 ⟨506894,0,450157,836215⟩ .leaf .leaf .leaf .leaf))))
    (.edge 9 (.edge 53 .leaf .leaf)
    (.edge 53 (.cut 9 ⟨506894,0,456981,832803⟩ .leaf .leaf .leaf .leaf) (.cut 9 ⟨506894,0,451243,835672⟩ .leaf .leaf .leaf .leaf))))) .leaf)
    (.edge 54
    (.edge 12
    (.edge 32
    (.cut 10 ⟨441284,0,395699,848567⟩ .leaf .leaf .leaf (.cut 7 ⟨571743,906192,429245,802544⟩ .leaf .leaf .leaf .leaf))
    (.edge 56 (.cut 10 ⟨441284,0,395699,848567⟩ .leaf .leaf .leaf .leaf) (.cut 10 ⟨441284,0,398705,847064⟩ .leaf .leaf .leaf .leaf))) (.edge 33 .leaf (.edge 32 .leaf .leaf))) (.edge 13 .leaf .leaf))))))
    (.edge 170
    (.edge 37 .leaf
    (.edge 250 (.edge 204 .leaf (.edge 59 .leaf .leaf)) (.edge 39 (.edge 57 .leaf (.edge 18 .leaf .leaf)) (.edge 57 .leaf .leaf))))
    (.edge 180
    (.edge 250 (.edge 211 (.edge 204 .leaf .leaf) .leaf) (.edge 60 (.edge 39 .leaf .leaf) (.edge 208 .leaf .leaf))) (.edge 164 (.edge 62 (.edge 83 .leaf .leaf) .leaf) (.edge 1 .leaf .leaf)))))

private theorem case3012_checked :
    Branch.check profiles joints ⟨3,0,1,2⟩ edgeList case3012 = true := by decide +kernel

def remaining24 : List Quad := [
  ⟨0,1,3,2⟩, ⟨0,2,0,1⟩, ⟨0,2,1,3⟩, ⟨0,2,3,1⟩, ⟨0,3,1,2⟩, ⟨0,3,2,1⟩,
  ⟨1,0,1,2⟩, ⟨1,0,2,3⟩, ⟨1,2,0,3⟩, ⟨1,2,1,0⟩, ⟨1,3,0,2⟩, ⟨1,3,2,0⟩,
  ⟨2,0,1,3⟩, ⟨2,0,2,1⟩, ⟨2,0,3,1⟩, ⟨2,0,4,1⟩, ⟨2,1,3,0⟩, ⟨2,3,1,0⟩,
  ⟨3,0,2,1⟩, ⟨3,1,0,2⟩, ⟨3,1,2,0⟩, ⟨3,2,0,1⟩, ⟨3,2,1,0⟩, ⟨4,0,2,1⟩]

theorem remaining24_length : remaining24.length = 24 := by decide +kernel

theorem remaining24_nodup : remaining24.Nodup := by decide +kernel

theorem remaining24_subset {q : Quad} (hq : q ∈ remaining24) : q ∈ remaining28 := by
  have h : ∀ p ∈ remaining24, p ∈ remaining28 := by decide +kernel
  exact h q hq

theorem mem_remaining24 {n j : ℕ} (hij : 9 < j) (hj : j ≤ n/2) {pos : ℕ → ℕ}
    (ht : ∀ p, pos p < 9) (hd : ∀ p, top n 9 p ∣ n-pos p)
    (hbad : ¬∃ q : ℕ, q.Prime ∧ 9 ≤ q ∧ q ∣ Nat.gcd (n.choose 9) (n.choose j))
    (hr : NineRestrictions n) : Quad.pack pos ∈ remaining24 := by
  have hn14 : 14 ≤ n := by omega
  have hfs : ∀ f ∈ profiles, f.bound n pos :=
    List.forall_mem_cons.mpr ⟨P54.bound hij hj ht hd hbad,
      List.forall_mem_cons.mpr ⟨P99.bound hij hj ht hd hbad, by simp⟩⟩
  have he : Holds n edgeList :=
    holds_append (MoreEdges.verified hr.1 hn14) (Multi.baseEdges_hold hr.1 hn14)
  have hc : ∀ p ∈ remaining28,
      p ≠ ⟨0,1,0,2⟩ → p ≠ ⟨1,0,3,2⟩ → p ≠ ⟨1,2,3,0⟩ → p ≠ ⟨3,0,1,2⟩ →
      p ∈ remaining24 := by decide +kernel
  exact hc _ (mem_remaining28 hij hj ht hd hbad hr)
    (Branch.exclude hn14 ht hd hr hfs verified he case0102_checked)
    (Branch.exclude hn14 ht hd hr hfs verified he case1032_checked)
    (Branch.exclude hn14 ht hd hr hfs verified he case1230_checked)
    (Branch.exclude hn14 ht hd hr hfs verified he case3012_checked)

end Erdos699.Peaks.Nine.Portfolio
