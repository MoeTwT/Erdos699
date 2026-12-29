module

public import Erdos699.EightMoreMass
public import Erdos699.EightNeighbor35Second
public import Erdos699.EightNeighbor57Third
public import Erdos699.EightNeighbor57Fourth

/-!
# The choice of weights on rows zero and one

The six corners supplement the common table when the two possible
axis estimates would both fail. Three come from the first price at
3 and 5, one from the second price and two from the prices at 5 and 7.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.PeakBoundary
open Nine Nine.Combine ProductTree Hk.Neighbors

set_option Elab.async false
set_option exponentiation.threshold 1000000000
set_option maxHeartbeats 16000000
set_option maxRecDepth 60000

namespace AxisPair

private def cap35 (b c : ℕ) : Row := ⟨⟨0,1,1,0⟩,⟨0,b,c,0⟩,b+c⟩
private def cap57 (d c : ℕ) : Row := ⟨⟨0,0,1,1⟩,⟨0,0,c,d⟩,c+d⟩

private theorem at35 {x : Quad} {b c : ℕ} (h : x.b < b ∨ x.c < c) :
    (cap35 b c).holds x := by
  simp only [cap35, Row.holds, Row.value, zero_mul, one_mul, min_self, zero_add, add_zero]
  omega

private theorem at57 {x : Quad} {d c : ℕ} (h : x.d < d ∨ x.c < c) :
    (cap57 d c).holds x := by
  simp only [cap57, Row.holds, Row.value, zero_mul, one_mul, min_self, zero_add, add_zero]
  omega

private def rows : List Row :=
  cap35 698935 730000 :: cap35 696010 732000 :: cap35 689922 739000 ::
  cap35 678472 750000 :: cap57 724110 717000 :: cap57 719054 726000 :: fullTable

private theorem validRows {n : ℕ} {w : Quad} (hn : 2^500000000 ≤ n)
    (hin : JointSlots.Input n w) : ProductTree.Valid rows (levels n) := by
  unfold rows
  refine List.forall_mem_cons.mpr ⟨at35 (high_three hn hin),?_⟩
  refine List.forall_mem_cons.mpr ⟨at35 (corner35 hn hin (by decide +kernel)),?_⟩
  refine List.forall_mem_cons.mpr ⟨at35 (corner35 hn hin (by decide +kernel)),?_⟩
  refine List.forall_mem_cons.mpr ⟨at35 (larger_five hn hin),?_⟩
  refine List.forall_mem_cons.mpr ⟨at57 (third_corner57 hn hin (by decide +kernel)),?_⟩
  exact List.forall_mem_cons.mpr
    ⟨at57 (fourth_corner57 hn hin (by decide +kernel)),full_valid hin hn⟩

private def targets : List (Quad × ℕ) :=
  [(⟨1,4,3,1⟩,6439000), (⟨1,3,4,1⟩,6439000)]

private def tree : Branch :=
  (.cut 690 ⟨0,748768,627337,0⟩
    (.tip 1 [])
    (.cut 54 ⟨0,0,608171,734659⟩
      (.tip 1 [])
      (.tip 1 [])
      (.cut 64 ⟨724902,0,0,702011⟩
        (.tip 1 [(1,692),(1,63)])
        (.tip 1 [])
        (.tip 1 [])
        (.tip 1 [(1,703)]))
      (.cut 640 ⟨0,646568,779383,0⟩
        (.tip 1 [])
        (.cut 719 ⟨747613,0,743222,0⟩
          (.cut 24 ⟨0,577237,877889,0⟩
            (.tip 1 [])
            (.cut 10 ⟨545736,0,943750,0⟩
              (.cut 734 ⟨0,525425,943425,0⟩
                (.tip 1 [])
                (.tip 1 [(1,688),(2,735)])
                (.tip 1 [(3,693)])
                (.tip 1 []))
              (.tip 1 [])
              (.cut 709 ⟨0,0,872993,598452⟩
                (.tip 1 [])
                (.tip 1 [])
                (.tip 1 [(1,688),(1,45)])
                (.tip 1 [(3,693)]))
              (.tip 1 []))
            (.cut 705 ⟨0,598881,852239,0⟩
              (.tip 1 [])
              (.cut 679 ⟨0,0,839574,619712⟩
                (.tip 1 [])
                (.tip 1 [])
                (.tip 1 [(1,64)])
                (.tip 1 [(2,698),(1,45)]))
              (.cut 28 ⟨0,0,813875,647330⟩
                (.tip 1 [])
                (.tip 1 [])
                (.cut 34 ⟨0,0,792455,674001⟩
                  (.tip 1 [])
                  (.tip 1 [])
                  (.tip 1 [(3,640),(1,64)])
                  (.tip 1 [(1,56),(1,49),(1,45)]))
                (.cut 40 ⟨698608,0,821438,0⟩
                  (.cut 623 ⟨0,629842,829937,0⟩
                    (.tip 1 [])
                    (.tip 1 [(1,688),(1,623),(1,39)])
                    (.tip 1 [(1,59),(1,49),(1,39)])
                    (.tip 1 []))
                  (.tip 1 [])
                  (.tip 1 [(2,49),(1,45)])
                  (.tip 1 [])))
              (.tip 1 []))
            (.tip 1 []))
          (.tip 1 [])
          (.cut 448 ⟨835000,0,688519,0⟩
            (.tip 1 [(1,64)])
            (.tip 1 [])
            (.tip 1 [(1,703)])
            (.tip 1 []))
          (.tip 1 []))
        (.cut 491 ⟨792000,692637,0,0⟩
          (.cut 62 ⟨0,706556,713853,0⟩
            (.tip 1 [])
            (.cut 3 ⟨0,678472,750000,0⟩
              (.tip 1 [])
              (.cut 719 ⟨747613,0,743222,0⟩
                (.cut 706 ⟨0,0,736679,703360⟩
                  (.tip 1 [])
                  (.tip 1 [])
                  (.tip 1 [(1,64)])
                  (.cut 726 ⟨0,673996,757182,0⟩
                    (.tip 1 [])
                    (.tip 1 [(3,701),(1,64)])
                    (.tip 1 [(3,726),(1,64)])
                    (.tip 1 [])))
                (.tip 1 [])
                (.cut 711 ⟨735475,0,0,683869⟩
                  (.tip 1 [(1,64)])
                  (.tip 1 [])
                  (.tip 1 [])
                  (.tip 1 [(1,42)]))
                (.tip 1 []))
              (.cut 711 ⟨735475,0,0,683869⟩
                (.cut 689 ⟨0,701050,722469,0⟩
                  (.tip 1 [])
                  (.cut 5 ⟨0,0,726000,719054⟩
                    (.tip 1 [])
                    (.tip 1 [])
                    (.cut 136 ⟨0,0,722297,723550⟩
                      (.tip 1 [])
                      (.tip 1 [])
                      (.tip 1 [(1,64)])
                      (.tip 1 [(3,689),(1,64)]))
                    (.cut 1 ⟨0,696010,732000,0⟩
                      (.tip 1 [])
                      (.cut 706 ⟨0,0,736679,703360⟩
                        (.tip 1 [])
                        (.tip 1 [])
                        (.tip 1 [(1,64)])
                        (.cut 2 ⟨0,689922,739000,0⟩
                          (.tip 1 [])
                          (.tip 1 [(3,697),(1,64)])
                          (.tip 1 [(1,64)])
                          (.tip 1 [])))
                      (.cut 0 ⟨0,698935,730000,0⟩
                        (.tip 1 [])
                        (.tip 1 [(1,64)])
                        (.tip 1 [(3,689),(1,64)])
                        (.tip 1 []))
                      (.tip 1 [])))
                  (.cut 4 ⟨0,0,717000,724110⟩
                    (.tip 1 [])
                    (.tip 1 [])
                    (.tip 1 [(3,61),(1,64)])
                    (.tip 1 [(3,689),(1,64)]))
                  (.tip 1 []))
                (.tip 1 [])
                (.tip 1 [])
                (.cut 8 ⟨753928,0,730859,0⟩
                  (.cut 0 ⟨0,698935,730000,0⟩
                    (.tip 1 [])
                    (.cut 2 ⟨0,689922,739000,0⟩
                      (.tip 1 [])
                      (.tip 1 [(3,697),(1,64)])
                      (.cut 1 ⟨0,696010,732000,0⟩
                        (.tip 1 [])
                        (.tip 1 [(1,64)])
                        (.tip 1 [(1,64)])
                        (.tip 1 []))
                      (.tip 1 []))
                    (.cut 689 ⟨0,701050,722469,0⟩
                      (.tip 1 [])
                      (.tip 1 [(3,689),(1,64)])
                      (.tip 1 [(3,689),(1,64)])
                      (.tip 1 []))
                    (.tip 1 []))
                  (.tip 1 [])
                  (.cut 656 ⟨773745,0,721698,0⟩
                    (.cut 689 ⟨0,701050,722469,0⟩
                      (.tip 1 [])
                      (.cut 64 ⟨750184,0,0,676728⟩
                        (.tip 1 [(3,0),(1,64)])
                        (.tip 1 [])
                        (.tip 1 [])
                        (.cut 42 ⟨767920,0,728918,0⟩
                          (.cut 0 ⟨0,698935,730000,0⟩
                            (.tip 1 [])
                            (.tip 1 [(1,42)])
                            (.tip 1 [(2,689),(1,42)])
                            (.tip 1 []))
                          (.tip 1 [])
                          (.tip 1 [(2,689),(1,42)])
                          (.tip 1 [])))
                      (.tip 1 [(3,689),(1,64)])
                      (.tip 1 []))
                    (.tip 1 [])
                    (.cut 280 ⟨776000,701910,0,0⟩
                      (.cut 275 ⟨772000,704722,0,0⟩
                        (.tip 1 [(3,689),(1,64)])
                        (.tip 1 [(3,689),(1,64)])
                        (.tip 1 [])
                        (.tip 1 []))
                      (.cut 277 ⟨780000,699360,0,0⟩
                        (.tip 1 [(3,80),(1,64)])
                        (.tip 1 [(1,64)])
                        (.tip 1 [])
                        (.tip 1 []))
                      (.tip 1 [])
                      (.tip 1 []))
                    (.tip 1 []))
                  (.tip 1 [])))
              (.tip 1 []))
            (.cut 702 ⟨674406,710423,0,0⟩
              (.cut 47 ⟨0,729275,694910,0⟩
                (.tip 1 [])
                (.cut 714 ⟨0,715344,703513,0⟩
                  (.tip 1 [])
                  (.tip 1 [(1,115),(2,714),(1,702)])
                  (.tip 1 [(1,115),(2,47),(1,702)])
                  (.tip 1 []))
                (.tip 1 [(1,54),(3,120)])
                (.tip 1 []))
              (.cut 711 ⟨735475,0,0,683869⟩
                (.cut 63 ⟨707326,709374,0,0⟩
                  (.tip 1 [(1,115),(2,61),(1,63)])
                  (.tip 1 [(3,61),(1,64)])
                  (.tip 1 [])
                  (.tip 1 []))
                (.tip 1 [])
                (.tip 1 [])
                (.cut 275 ⟨772000,704722,0,0⟩
                  (.tip 1 [(3,61),(1,64)])
                  (.tip 1 [(1,64)])
                  (.tip 1 [])
                  (.tip 1 [])))
              (.tip 1 [])
              (.tip 1 []))
            (.tip 1 []))
          (.cut 784 ⟨812000,0,699900,0⟩
            (.cut 8 ⟨753928,0,730859,0⟩
              (.cut 730 ⟨0,674806,755300,0⟩
                (.tip 1 [])
                (.cut 706 ⟨0,0,736679,703360⟩
                  (.tip 1 [])
                  (.tip 1 [])
                  (.tip 1 [(1,64)])
                  (.cut 32 ⟨729884,0,756326,0⟩
                    (.cut 701 ⟨0,662514,771257,0⟩
                      (.tip 1 [])
                      (.tip 1 [(3,701),(1,64)])
                      (.tip 1 [(1,700),(2,726)])
                      (.tip 1 []))
                    (.tip 1 [])
                    (.tip 1 [(3,66),(1,64)])
                    (.tip 1 [])))
                (.cut 642 ⟨0,0,736338,703497⟩
                  (.tip 1 [])
                  (.tip 1 [])
                  (.cut 64 ⟨724901,0,0,702011⟩
                    (.tip 1 [(1,706)])
                    (.tip 1 [])
                    (.tip 1 [])
                    (.tip 1 [(1,64)]))
                  (.cut 3 ⟨0,678472,750000,0⟩
                    (.tip 1 [])
                    (.tip 1 [(3,726),(1,64)])
                    (.cut 719 ⟨747613,0,743222,0⟩
                      (.tip 1 [(3,697),(1,64)])
                      (.tip 1 [])
                      (.tip 1 [(3,2),(1,64)])
                      (.tip 1 []))
                    (.tip 1 [])))
                (.tip 1 []))
              (.tip 1 [])
              (.cut 64 ⟨750184,0,0,676728⟩
                (.tip 1 [(1,64)])
                (.tip 1 [])
                (.tip 1 [])
                (.cut 656 ⟨775260,0,720183,0⟩
                  (.tip 1 [(1,42)])
                  (.tip 1 [])
                  (.tip 1 [(1,653)])
                  (.tip 1 [])))
              (.tip 1 []))
            (.tip 1 [])
            (.cut 806 ⟨854000,655968,0,0⟩
              (.tip 1 [(1,64)])
              (.tip 1 [(1,703)])
              (.tip 1 [])
              (.tip 1 []))
            (.tip 1 []))
          (.tip 1 [])
          (.tip 1 []))
        (.tip 1 [])))
    (.cut 725 ⟨672706,711560,0,0⟩
      (.cut 731 ⟨0,871348,491261,0⟩
        (.tip 1 [])
        (.cut 194 ⟨0,811212,569041,0⟩
          (.tip 1 [])
          (.cut 716 ⟨0,0,581816,817916⟩
            (.tip 1 [])
            (.tip 1 [])
            (.tip 1 [(2,118),(1,681)])
            (.tip 1 [(1,686),(3,722)]))
          (.cut 127 ⟨0,0,536554,870051⟩
            (.tip 1 [])
            (.tip 1 [])
            (.tip 1 [(2,125),(1,732)])
            (.tip 1 [(2,125),(1,241)]))
          (.tip 1 []))
        (.cut 265 ⟨0,910261,423957,0⟩
          (.tip 1 [])
          (.tip 1 [(2,121),(1,732)])
          (.tip 1 [(2,69),(1,732)])
          (.tip 1 []))
        (.tip 1 []))
      (.cut 64 ⟨724902,0,0,702011⟩
        (.tip 1 [(1,729)])
        (.tip 1 [])
        (.tip 1 [])
        (.tip 1 [(1,703)]))
      (.tip 1 [])
      (.tip 1 []))
    (.tip 1 []))

private theorem checked :
    ProductTree.inspectAny rows targets ⟨999999,999999,999999,999999⟩ tree = true := by
  decide +kernel

theorem upper {n : ℕ} {w : Quad} (hn : 2^500000000 ≤ n)
    (hin : JointSlots.Input n w) :
    let x := levels n
    x.a + 4*x.b + 3*x.c + x.d < 6439000 ∨ x.a + 3*x.b + 4*x.c + x.d < 6439000 := by
  dsimp only
  by_contra! h
  have hx := levels_max ((show 9 ≤ 14 by decide).trans hin.hn14)
  apply ProductTree.soundAny (validRows hn hin) hx checked
  simp only [targets, List.forall_mem_cons, List.not_mem_nil, false_implies]
  clear * - h
  exact ⟨by simp only [Quad.dot]; omega, by simp only [Quad.dot]; omega, fun _ => trivial⟩

end AxisPair

theorem axis5102 {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩) :
    let x := levels n
    x.a + 4*x.b + 3*x.c + x.d < 6439000 ∨ x.a + 3*x.b + 4*x.c + x.d < 6439000 := by
  choose pos ht hd using fun p => Slots.locate (by decide : 1 ≤ 8) n p
  have he : (Quad.pack pos).LE ⟨7,7,7,7⟩ :=
    ⟨Nat.le_of_lt_succ (ht 2), Nat.le_of_lt_succ (ht 3),
      Nat.le_of_lt_succ (ht 5), Nat.le_of_lt_succ (ht 7)⟩
  exact AxisPair.upper (triple_large hij hj hbad (Or.inr (Or.inl hr)))
    (JointSlots.input hij hj hbad he (hd 2) (hd 3) (hd 5) (hd 7))

end Erdos699.Peaks.Eight.PeakBoundary
