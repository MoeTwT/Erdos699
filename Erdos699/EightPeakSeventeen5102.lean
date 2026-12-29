module

public import Erdos699.EightMoreMass
public import Erdos699.EightNeighbor35Second

/-!
# A simultaneous upper bound on two linear forms for placement 5102

The two estimates at 3 and 5 supply three additional corners. Each leaf
uses a combination of the capped rows to exclude one of the two targets.
The comparison starts with the full box of four levels.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.PeakBoundary
open Nine Nine.Combine ProductTree Hk.Neighbors

set_option Elab.async false
set_option exponentiation.threshold 1000000000
set_option maxHeartbeats 12000000
set_option maxRecDepth 60000

namespace Seventeen

private def cap (b c : ℕ) : Row := ⟨⟨0,1,1,0⟩,⟨0,b,c,0⟩,b+c⟩

private theorem cap_holds {x : Quad} {b c : ℕ} (h : x.b < b ∨ x.c < c) :
    (cap b c).holds x := by
  simp only [cap, Row.holds, Row.value, zero_mul, one_mul, min_self, zero_add, add_zero]
  omega

private def rows : List Row :=
  cap 698935 730000 :: cap 695395 732500 :: cap 685200 745000 :: fullTable

private theorem validRows {n : ℕ} {w : Quad} (hn : 2^500000000 ≤ n)
    (hin : JointSlots.Input n w) : Valid rows (levels n) :=
  List.forall_mem_cons.mpr ⟨cap_holds (high_three hn hin), List.forall_mem_cons.mpr
    ⟨cap_holds (corner35 hn hin (by decide +kernel)), List.forall_mem_cons.mpr
      ⟨cap_holds (second_corner35 hn hin (by decide +kernel)), full_valid hin hn⟩⟩⟩

private def targets : List (Quad × ℕ) :=
  [(⟨2,3,3,2⟩,7172000), (⟨2,3,4,2⟩,7924000)]

private def tree : Branch :=
  (.cut 687 ⟨0,748769,627337,0⟩
    (.tip 1 [])
    (.cut 51 ⟨0,0,608171,734656⟩
      (.tip 1 [])
      (.tip 1 [])
      (.cut 19 ⟨732125,0,0,686036⟩
        (.cut 198 ⟨0,0,539550,861506⟩
          (.tip 1 [])
          (.tip 1 [])
          (.tip 1 [(2,689),(2,60)])
          (.tip 1 [(2,725),(2,60)]))
        (.tip 1 [])
        (.tip 1 [])
        (.cut 804 ⟨857000,654010,0,0⟩
          (.tip 1 [(2,60)])
          (.tip 1 [(2,700)])
          (.tip 1 [])
          (.tip 1 [])))
      (.cut 14 ⟨729987,0,756036,0⟩
        (.cut 702 ⟨0,598881,852239,0⟩
          (.tip 1 [])
          (.cut 696 ⟨0,0,842787,603480⟩
            (.tip 1 [])
            (.tip 1 [])
            (.cut 53 ⟨0,0,801895,672516⟩
              (.tip 1 [])
              (.tip 1 [])
              (.tip 1 [(2,693),(1,42)])
              (.tip 1 [(2,685),(1,42)]))
            (.cut 6 ⟨625141,0,894023,0⟩
              (.cut 24 ⟨0,537799,928259,0⟩
                (.tip 1 [])
                (.tip 1 [(2,709),(1,732)])
                (.tip 1 [(3,690)])
                (.tip 1 []))
              (.tip 1 [])
              (.tip 1 [(1,695),(2,42)])
              (.tip 1 [])))
          (.cut 637 ⟨0,647666,778285,0⟩
            (.tip 1 [])
            (.cut 31 ⟨0,0,792455,674001⟩
              (.tip 1 [])
              (.tip 1 [])
              (.cut 697 ⟨0,0,764817,693199⟩
                (.tip 1 [])
                (.tip 1 [])
                (.tip 1 [(2,697),(1,29)])
                (.tip 1 [(2,693),(1,41)]))
              (.cut 628 ⟨0,0,814735,646789⟩
                (.tip 1 [])
                (.tip 1 [])
                (.cut 42 ⟨711653,0,799586,0⟩
                  (.tip 1 [(2,53),(1,43)])
                  (.tip 1 [])
                  (.tip 1 [(1,46),(2,42)])
                  (.tip 1 []))
                (.cut 36 ⟨694591,0,828162,0⟩
                  (.tip 1 [(2,685),(1,641)])
                  (.tip 1 [])
                  (.tip 1 [(1,46),(2,42)])
                  (.tip 1 []))))
            (.cut 77 ⟨0,701452,721496,0⟩
              (.tip 1 [])
              (.cut 639 ⟨0,0,736338,703497⟩
                (.tip 1 [])
                (.tip 1 [])
                (.cut 133 ⟨0,0,722367,723480⟩
                  (.tip 1 [])
                  (.tip 1 [])
                  (.tip 1 [(3,686),(2,61)])
                  (.cut 1 ⟨0,695395,732500,0⟩
                    (.tip 1 [])
                    (.cut 703 ⟨0,0,734909,705130⟩
                      (.tip 1 [])
                      (.tip 1 [])
                      (.tip 1 [(2,61)])
                      (.tip 1 [(2,61)]))
                    (.cut 0 ⟨0,698935,730000,0⟩
                      (.tip 1 [])
                      (.tip 1 [(2,61)])
                      (.tip 1 [(3,686),(2,61)])
                      (.tip 1 []))
                    (.tip 1 [])))
                (.cut 727 ⟨0,676637,753470,0⟩
                  (.tip 1 [])
                  (.cut 697 ⟨0,0,768778,689237⟩
                    (.tip 1 [])
                    (.tip 1 [])
                    (.cut 697 ⟨0,0,763074,694941⟩
                      (.tip 1 [])
                      (.tip 1 [])
                      (.tip 1 [(3,723),(2,61)])
                      (.cut 723 ⟨0,673996,757182,0⟩
                        (.tip 1 [])
                        (.tip 1 [(2,697),(1,29)])
                        (.tip 1 [(3,723)])
                        (.tip 1 [])))
                    (.cut 698 ⟨0,662514,771257,0⟩
                      (.tip 1 [])
                      (.tip 1 [(3,698)])
                      (.cut 723 ⟨0,673996,757182,0⟩
                        (.tip 1 [])
                        (.tip 1 [(2,697),(1,29)])
                        (.tip 1 [(3,723)])
                        (.tip 1 []))
                      (.tip 1 [])))
                  (.cut 2 ⟨0,685200,745000,0⟩
                    (.tip 1 [])
                    (.tip 1 [(3,723),(2,61)])
                    (.tip 1 [(3,694),(2,61)])
                    (.tip 1 []))
                  (.tip 1 [])))
              (.cut 722 ⟨673292,710972,0,0⟩
                (.cut 711 ⟨0,715344,703513,0⟩
                  (.tip 1 [])
                  (.tip 1 [(2,112),(2,686),(1,699)])
                  (.tip 1 [(1,112),(3,117)])
                  (.tip 1 []))
                (.cut 58 ⟨0,706415,714196,0⟩
                  (.tip 1 [])
                  (.tip 1 [(3,686),(2,61)])
                  (.tip 1 [(3,58),(2,61)])
                  (.tip 1 []))
                (.tip 1 [])
                (.tip 1 []))
              (.tip 1 []))
            (.tip 1 []))
          (.tip 1 []))
        (.tip 1 [])
        (.cut 646 ⟨878804,0,635280,0⟩
          (.cut 699 ⟨674406,710423,0,0⟩
            (.cut 58 ⟨0,706415,714196,0⟩
              (.tip 1 [])
              (.tip 1 [(3,694)])
              (.tip 1 [(1,112),(3,117)])
              (.tip 1 []))
            (.cut 784 ⟨809000,0,701735,0⟩
              (.cut 61 ⟨750184,0,0,676728⟩
                (.cut 639 ⟨0,0,736338,703497⟩
                  (.tip 1 [])
                  (.tip 1 [])
                  (.cut 133 ⟨0,0,722367,723480⟩
                    (.tip 1 [])
                    (.tip 1 [])
                    (.cut 58 ⟨0,706415,714196,0⟩
                      (.tip 1 [])
                      (.tip 1 [(3,686),(2,61)])
                      (.tip 1 [(3,58),(2,61)])
                      (.tip 1 []))
                    (.cut 686 ⟨0,701050,722469,0⟩
                      (.tip 1 [])
                      (.cut 1 ⟨0,695395,732500,0⟩
                        (.tip 1 [])
                        (.cut 703 ⟨0,0,734909,705130⟩
                          (.tip 1 [])
                          (.tip 1 [])
                          (.tip 1 [(2,61)])
                          (.tip 1 [(2,61)]))
                        (.cut 0 ⟨0,698935,730000,0⟩
                          (.tip 1 [])
                          (.tip 1 [(2,61)])
                          (.tip 1 [(3,686),(2,61)])
                          (.tip 1 []))
                        (.tip 1 []))
                      (.tip 1 [(3,686),(2,61)])
                      (.tip 1 [])))
                  (.cut 2 ⟨0,685200,745000,0⟩
                    (.tip 1 [])
                    (.tip 1 [(3,723),(2,61)])
                    (.cut 1 ⟨0,695395,732500,0⟩
                      (.tip 1 [])
                      (.tip 1 [(3,694),(2,61)])
                      (.tip 1 [(3,129),(2,61)])
                      (.tip 1 []))
                    (.tip 1 [])))
                (.tip 1 [])
                (.tip 1 [])
                (.cut 653 ⟨773745,0,721698,0⟩
                  (.cut 2 ⟨0,685200,745000,0⟩
                    (.tip 1 [])
                    (.cut 716 ⟨747613,0,743222,0⟩
                      (.tip 1 [(3,723)])
                      (.tip 1 [])
                      (.tip 1 [(2,39)])
                      (.tip 1 []))
                    (.cut 686 ⟨0,701050,722469,0⟩
                      (.tip 1 [])
                      (.cut 5 ⟨753928,0,730859,0⟩
                        (.tip 1 [(3,694),(1,61),(1,716)])
                        (.tip 1 [])
                        (.tip 1 [(2,0),(2,39)])
                        (.tip 1 []))
                      (.tip 1 [(3,686),(1,61),(1,653)])
                      (.tip 1 []))
                    (.tip 1 []))
                  (.tip 1 [])
                  (.cut 476 ⟨787000,695351,0,0⟩
                    (.cut 277 ⟨776000,701910,0,0⟩
                      (.tip 2 [(5,686),(3,653),(1,60)])
                      (.tip 1 [(2,77),(2,653)])
                      (.tip 1 [])
                      (.tip 1 []))
                    (.cut 644 ⟨791477,0,712812,0⟩
                      (.tip 1 [(2,653)])
                      (.tip 1 [])
                      (.tip 1 [(2,38)])
                      (.tip 1 []))
                    (.tip 1 [])
                    (.tip 1 []))
                  (.tip 1 [])))
              (.tip 1 [])
              (.cut 382 ⟨796000,0,0,670501⟩
                (.cut 61 ⟨744128,0,0,682784⟩
                  (.tip 1 [(2,61)])
                  (.tip 1 [])
                  (.tip 1 [])
                  (.tip 1 [(2,61)]))
                (.tip 1 [])
                (.tip 1 [])
                (.cut 321 ⟨826000,674875,0,0⟩
                  (.tip 1 [(2,635)])
                  (.tip 1 [(2,654)])
                  (.tip 1 [])
                  (.tip 1 [])))
              (.tip 1 []))
            (.tip 1 [])
            (.tip 1 []))
          (.tip 1 [])
          (.cut 804 ⟨857000,654010,0,0⟩
            (.tip 1 [(2,51),(1,672),(2,60)])
            (.tip 1 [(2,700)])
            (.tip 1 [])
            (.tip 1 []))
          (.tip 1 []))
        (.tip 1 [])))
    (.cut 722 ⟨672706,711560,0,0⟩
      (.cut 141 ⟨0,876521,477910,0⟩
        (.tip 1 [])
        (.cut 101 ⟨0,0,564231,842164⟩
          (.tip 1 [])
          (.tip 1 [])
          (.cut 720 ⟨0,0,461631,887234⟩
            (.tip 1 [])
            (.tip 1 [])
            (.tip 1 [(2,729)])
            (.tip 1 [(1,122),(2,238)]))
          (.cut 115 ⟨0,810741,578002,0⟩
            (.tip 1 [])
            (.tip 1 [(1,725),(3,719)])
            (.tip 1 [(2,85),(1,122),(2,724)])
            (.tip 1 [])))
        (.cut 159 ⟨0,888901,0,833553⟩
          (.tip 1 [])
          (.tip 1 [(1,141),(2,729)])
          (.tip 1 [])
          (.tip 1 [(2,143),(1,710)]))
        (.tip 1 []))
      (.cut 61 ⟨724901,0,0,702011⟩
        (.cut 138 ⟨0,0,554527,854380⟩
          (.tip 1 [])
          (.tip 1 [])
          (.tip 1 [(2,726)])
          (.tip 1 [(2,725),(2,60)]))
        (.tip 1 [])
        (.tip 1 [])
        (.cut 548 ⟨872000,625950,0,0⟩
          (.tip 1 [(2,61)])
          (.tip 1 [(2,700)])
          (.tip 1 [])
          (.tip 1 [])))
      (.tip 1 [])
      (.tip 1 []))
    (.tip 1 []))

private theorem checked :
    ProductTree.inspectAny rows targets ⟨999999,999999,999999,999999⟩ tree = true := by
  decide +kernel

theorem upper {n : ℕ} {w : Quad} (hn : 2^500000000 ≤ n)
    (hin : JointSlots.Input n w) :
    let x := levels n
    2*x.sum + x.b + x.c < 7172000 ∨ 2*x.sum + x.b + 2*x.c < 7924000 := by
  dsimp only
  by_contra! h
  have hx := levels_max ((show 9 ≤ 14 by decide).trans hin.hn14)
  apply ProductTree.soundAny (validRows hn hin) hx checked
  simp only [targets, List.forall_mem_cons, List.not_mem_nil, false_implies]
  clear * - h
  simp only [Quad.sum] at h
  exact ⟨by simp only [Quad.dot]; omega, by simp only [Quad.dot]; omega, fun _ => trivial⟩

end Seventeen

theorem seventeen5102 {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩) :
    let x := levels n
    2*x.sum + x.b + x.c < 7172000 ∨ 2*x.sum + x.b + 2*x.c < 7924000 := by
  choose pos ht hd using fun p => Slots.locate (by decide : 1 ≤ 8) n p
  have he : (Quad.pack pos).LE ⟨7,7,7,7⟩ :=
    ⟨Nat.le_of_lt_succ (ht 2), Nat.le_of_lt_succ (ht 3),
      Nat.le_of_lt_succ (ht 5), Nat.le_of_lt_succ (ht 7)⟩
  exact Seventeen.upper (triple_large hij hj hbad (Or.inr (Or.inl hr)))
    (JointSlots.input hij hj hbad he (hd 2) (hd 3) (hd 5) (hd 7))

end Erdos699.Peaks.Eight.PeakBoundary
