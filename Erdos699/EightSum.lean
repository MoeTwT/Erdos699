module

public import Erdos699.EightTriple
public import Erdos699.NinePairBounds
public import Erdos699.NinePeakPairs
public import Erdos699.NineMoreEdges
public import Erdos699.NineTwoThree

/-!
# A joint upper bound for the four exponents

No exceptional-pair hypothesis is used. At each leaf the sum is bounded
either by the four individual caps, or by the cap at 5 together with
the joint bound on 2, 3 and 7.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight
open Nine Fourteen

set_option exponentiation.threshold 1000000000
set_option maxHeartbeats 4000000
set_option maxRecDepth 50000

private def sumEdges : List Fourteen.Edge :=
  Envelope.baseEdges ++ PairBounds.edges ++ PeakPairs.edges ++ MoreEdges.edges ++ TwoThree.edges

private theorem sum_edges {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    Fourteen.Holds n sumEdges := by
  intro e he
  simp only [sumEdges, List.mem_append] at he
  rcases he with (((h|h)|h)|h)|h
  · exact Envelope.verified hn hn14 e h
  · exact PairBounds.verified hn hn14 e h
  · exact PeakPairs.verified hn hn14 e h
  · exact MoreEdges.verified hn hn14 e h
  · exact TwoThree.verified hn hn14 e h

private def sumTest : (ℕ → ℕ) → Fourteen.Tree → Bool
  | U, .leaf => decide (U 2 + U 3 + U 5 + U 7 ≤ 2957119 ∨ 2425000 + U 5 ≤ 2957119)
  | U, .split i l r =>
    match sumEdges[i]? with
    | none => false
    | some (p,q,u,v) => sumTest (tighten U p u) l && sumTest (tighten U q v) r

private theorem sum_verified {n : ℕ} {U : ℕ → ℕ} {t : Fourteen.Tree}
    (he : Fourteen.Holds n sumEdges)
    (ht : (levels n).a + (levels n).b + (levels n).d ≤ 2425000)
    (hu : ∀ p, Fourteen.level 1000000 n p ≤ U p) (hw : sumTest U t = true) :
    (levels n).sum ≤ 2957119 := by
  induction t generalizing U with
  | leaf =>
    simp only [sumTest, decide_eq_true_eq] at hw
    have h2 : (levels n).a ≤ U 2 := (Envelope.compare (by decide)).trans (hu 2)
    have h3 : (levels n).b ≤ U 3 := (Envelope.compare (by decide)).trans (hu 3)
    have h5 : (levels n).c ≤ U 5 := (Envelope.compare (by decide)).trans (hu 5)
    have h7 : (levels n).d ≤ U 7 := (Envelope.compare (by decide)).trans (hu 7)
    unfold Quad.sum
    omega
  | split i l r ihl ihr =>
    have shrink {p u : ℕ} (h : Fourteen.level 1000000 n p ≤ u)
        (q : ℕ) : Fourteen.level 1000000 n q ≤ tighten U p u q := by
      unfold tighten
      split
      · rename_i hq
        subst q
        exact le_min (hu p) h
      · exact hu q
    cases hi : sumEdges[i]? with
    | none => simp [sumTest, hi] at hw
    | some e =>
      rcases e with ⟨p,q,u,v⟩
      simp only [sumTest, hi, Bool.and_eq_true] at hw
      rcases he _ (List.mem_of_getElem? hi) with h | h
      · exact ihl (shrink h) hw.1
      · exact ihr (shrink h) hw.2

private def sumTree : Fourteen.Tree :=
  (.split 40
    (.split 9
      (.split 67
        (.split 68 .leaf
          (.split 99
            (.split 93
              (.split 94
                (.split 92 .leaf .leaf)
                (.split 12
                  (.split 95 .leaf .leaf)
                  (.split 109
                    (.split 92 .leaf .leaf) .leaf)))
              (.split 37
                (.split 0 .leaf .leaf) .leaf))
            (.split 93 .leaf .leaf))) .leaf)
      (.split 21
        (.split 68 .leaf
          (.split 93 .leaf .leaf))
        (.split 97
          (.split 33 .leaf .leaf) .leaf)))
    (.split 9
      (.split 61
        (.split 81
          (.split 23 .leaf .leaf)
          (.split 8
            (.split 91 .leaf .leaf)
            (.split 82 .leaf .leaf)))
        (.split 12
          (.split 43
            (.split 99 .leaf .leaf) .leaf)
          (.split 99
            (.split 18 .leaf .leaf) .leaf)))
      (.split 80
        (.split 81
          (.split 23
            (.split 21
              (.split 46 .leaf .leaf) .leaf)
            (.split 79 .leaf .leaf))
          (.split 8
            (.split 91 .leaf .leaf)
            (.split 88
              (.split 83
                (.split 89 .leaf .leaf) .leaf) .leaf)))
        (.split 21 .leaf
          (.split 34
            (.split 58
              (.split 50 .leaf .leaf)
              (.split 130 .leaf
                (.split 54 .leaf
                  (.split 49 .leaf
                    (.split 73 .leaf
                      (.split 55
                        (.split 32 .leaf
                          (.split 71 .leaf .leaf)) .leaf))))))
            (.split 97
              (.split 33 .leaf .leaf) .leaf))))))

private theorem sum_checked : sumTest (fun _ => 1000000) sumTree = true := by
  decide +kernel

theorem sum_le {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    (Nine.levels n).sum ≤ 2957119 :=
  sum_verified (sum_edges hn hn14) (triple237 hn hn14)
    (Fourteen.level_max hn14 1000000) sum_checked

theorem sum_eight_le {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    (Quad.pack (low 8 1000000 n)).sum ≤ 2957119 :=
  (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (low89 (p:=2) (by decide))
    (low89 (p:=3) (by decide))) (low89 (p:=5) (by decide))) (low89 (p:=7) (by decide))).trans
      (sum_le hn hn14)

end Erdos699.Peaks.Eight
