module

public import Erdos699.EightEarlyLastFiveTree
public import Erdos699.EightEarlyLastFiveSmall
public import Erdos699.EightEarlyLastFiveLarge
public import Erdos699.EightEarlySevenPoly75
public import Erdos699.EightEarlyLastFivePoly85

/-!
# An upper bound from one of two interpolation profiles

On each leaf of each tree the certificate can choose a different
profile for each of the two orders of the primes 3 and 7.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.LastFive
open Slots Nine Fourteen Grid

set_option exponentiation.threshold 1000000000
set_option maxHeartbeats 20000000
set_option maxRecDepth 50000

def excluded : List Quad := [⟨0,1,7,2⟩,⟨0,2,7,1⟩]

private def accept (U : Quad) (r : Cut) : Bool :=
  excluded.all fun v =>
    test (v.map LastSeven.P75.m) U r 222999000 || test (v.map P85.m) U r 201999000

private def base : List Fourteen.Edge :=
  Envelope.baseEdges ++ PairBounds.edges ++ PeakPairs.edges ++ MoreEdges.edges ++ TwoThree.edges ++ Pair37.edges ++ Small.pairs

private def extra := base ++ TailPairs.edges ++ FinalPairs.edges ++ Large.pairs

private theorem base_holds {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    Fourteen.Holds n base :=
  holds_append (holds_append (holds_append (holds_append (holds_append (holds_append
    (Envelope.verified hn hn14) (PairBounds.verified hn hn14)) (PeakPairs.verified hn hn14))
    (MoreEdges.verified hn hn14)) (TwoThree.verified hn hn14))
    (Pair37.verified hn hn14)) (Small.pairs_verified hn hn14)

private theorem lower_height {h H n : ℕ} (hH : h ≤ H) (hn : 2^H ≤ n) : 2^h ≤ n :=
  (Nat.pow_le_pow_right (by decide : 0 < 2) hH).trans hn

private theorem extra_holds {n : ℕ} (hn : 2^475000000 ≤ n) (hn14 : 14 ≤ n) :
    Fourteen.Holds n extra :=
  holds_append (holds_append (holds_append (base_holds
    (lower_height (by decide : 100000000 ≤ 475000000) hn)
    hn14) (TailPairs.verified hn hn14)) (FinalPairs.verified hn hn14)) (Large.pairs_verified hn hn14)

private def left : Branch :=
  (.pair 40 (.pair 142 (.pair 68 (.pair 119 (.three 37 554603 830602 932330 (.tip 2)
  (.tip 37) (.tip 37)) (.three 46 556909 816580 903977 (.tip 36) (.tip 37) (.tip 11)))
  (.pair 12 (.tip 37) (.tip 11))) (.pair 155 (.pair 67 (.pair 93 (.tip 11) (.tip
  3)) (.three 39 546955 895071 819664 (.tip 40) (.tip 11) (.pair 18 (.tip 39) (.tip
  39)))) (.pair 67 (.tip 31) (.tip 18)))) (.pair 12 (.pair 79 (.tip 29) (.tip 8))
  (.pair 18 (.tip 18) (.tip 18))))

private def right : Branch :=
  (.pair 21 (.pair 40 (.pair 94 (.tip 20) (.tip 29)) (.tip 29)) (.pair 80 (.tip
  29) (.pair 97 (.pair 34 (.tip 29) (.pair 101 (.tip 29) (.pair 158 (.tip 29)
  (.tip 24)))) (.pair 34 (.tip 29) (.pair 103 (.tip 29) (.pair 159 (.tip 24) (.tip
  47)))))))

private def upperTree : Branch :=
  (.pair 195 (.pair 40 (.pair 155 (.pair 94 (.pair 143 (.pair 68 (.pair 119 (.three
  46 559127 814362 903977 (.tip 2) (.pair 160 (.tip 46) (.tip 36)) (.tip 11)) (.three
  46 566894 816580 893992 (.tip 36) (.three 46 590337 783152 903977 (.tip 46) (.tip 13)
  (.tip 13)) (.tip 11))) (.pair 12 (.pair 93 (.tip 38) (.tip 3)) (.three 35 580227
  836190 858873 (.tip 11) (.tip 38) (.three 3 607793 843064 836561 (.tip 11) (.tip 3)
  (.tip 3))))) (.pair 67 (.pair 95 (.three 35 580227 826313 868750 (.tip 43) (.tip 38)
  (.tip 13)) (.pair 37 (.tip 13) (.tip 13))) (.pair 153 (.three 42 538791 873658 846152
  (.tip 40) (.three 35 580227 831001 864062 (.tip 11) (.tip 38) (.tip 13)) (.three 4
  538597 896287 806420 (.tip 39) (.three 3 614153 843064 830200 (.tip 3) (.tip 3) (.pair
  36 (.tip 26) (.tip 26))) (.pair 18 (.tip 39) (.tip 39)))) (.three 4 538597 896287
  806420 (.tip 45) (.three 3 602230 843064 842124 (.tip 11) (.tip 13) (.three 3 616167
  843064 828186 (.tip 3) (.tip 3) (.tip 26))) (.pair 18 (.tip 39) (.pair 156 (.tip
  39) (.tip 39))))))) (.pair 99 (.pair 12 (.pair 0 (.three 44 630934 794276 822778 (.tip
  13) (.pair 93 (.three 28 617019 767675 856652 (.tip 13) (.pair 95 (.pair 203 (.tip
  13) (.tip 1)) (.tip 1)) (.pair 203 (.tip 28) (.tip 1))) (.pair 203 (.three 28
  617019 782363 841964 (.tip 28) (.tip 28) (.tip 0)) (.tip 1))) (.pair 203 (.pair 37
  (.tip 0) (.three 0 646729 820035 812467 (.tip 0) (.tip 0) (.pair 202 (.tip 0)
  (.tip 1)))) (.tip 1))) (.pair 37 (.pair 203 (.pair 165 (.tip 0) (.tip 1)) (.tip
  1)) (.pair 203 (.pair 202 (.tip 0) (.tip 0)) (.tip 1)))) (.pair 69 (.pair 156
  (.tip 45) (.pair 67 (.three 28 610421 782363 848562 (.tip 43) (.tip 13) (.tip 0))
  (.pair 157 (.three 5 549046 891105 842406 (.tip 39) (.three 3 598166 843064 846187 (.tip
  12) (.tip 13) (.three 3 616021 843064 828333 (.tip 3) (.tip 3) (.tip 26))) (.three
  4 538597 896718 805989 (.tip 39) (.three 3 617911 843064 826442 (.tip 3) (.tip 3)
  (.tip 26)) (.pair 18 (.pair 36 (.tip 31) (.three 4 538597 910569 792138 (.tip 4)
  (.tip 4) (.pair 39 (.three 39 547443 924095 790153 (.tip 39) (.tip 39) (.three 39
  547443 925087 789160 (.tip 39) (.tip 10) (.tip 10))) (.tip 31)))) (.tip 39)))) (.three 3
  607965 833347 846106 (.tip 12) (.tip 38) (.tip 0))))) (.three 26 623158 804372 827268 (.three
  35 580227 844706 850357 (.tip 43) (.tip 13) (.tip 3)) (.three 28 617019 772723 851604
  (.tip 13) (.pair 203 (.tip 13) (.tip 1)) (.tip 0)) (.pair 201 (.pair 157 (.tip
  26) (.pair 67 (.three 0 645652 820035 813545 (.tip 0) (.tip 0) (.pair 164 (.tip
  0) (.tip 9))) (.three 0 645652 820035 813545 (.tip 0) (.tip 0) (.three 0 646729
  820035 812467 (.tip 0) (.tip 0) (.tip 17))))) (.pair 203 (.three 0 646729 820035 812467
  (.tip 0) (.tip 0) (.tip 8)) (.tip 1)))))) (.pair 93 (.pair 95 (.pair 203 (.tip
  1) (.pair 92 (.pair 161 (.tip 1) (.tip 1)) (.tip 1))) (.tip 1)) (.tip 1))))
  (.pair 69 (.pair 18 (.tip 31) (.pair 156 (.tip 18) (.tip 31))) (.pair 99 (.tip
  16) (.tip 1)))) (.pair 61 (.pair 81 (.tip 1) (.tip 1)) (.pair 12 (.pair 99
  (.pair 43 (.tip 1) (.tip 8)) (.tip 1)) (.pair 69 (.pair 156 (.tip 18) (.pair
  36 (.tip 31) (.tip 31))) (.pair 99 (.tip 16) (.tip 1)))))) (.pair 21 (.pair 40
  (.pair 94 (.pair 68 (.tip 20) (.tip 23)) (.pair 0 (.pair 163 (.pair 93 (.pair
  95 (.pair 162 (.pair 92 (.pair 161 (.tip 23) (.tip 19)) (.tip 19)) (.tip 19))
  (.pair 162 (.tip 19) (.tip 19))) (.tip 32)) (.tip 29)) (.tip 29))) (.pair 81 (.tip
  29) (.tip 1))) (.pair 80 (.tip 29) (.pair 97 (.pair 183 (.tip 29) (.pair 33
  (.pair 194 (.pair 188 (.tip 1) (.pair 170 (.tip 1) (.tip 15))) (.pair 186 (.tip
  29) (.pair 158 (.pair 178 (.pair 190 (.tip 15) (.tip 15)) (.pair 177 (.pair 190
  (.tip 29) (.pair 198 (.tip 29) (.tip 29))) (.pair 198 (.tip 15) (.tip 15)))) (.tip
  29)))) (.pair 34 (.tip 29) (.pair 177 (.tip 29) (.pair 158 (.tip 22) (.tip 24))))))
  (.pair 177 (.tip 29) (.pair 34 (.tip 29) (.pair 159 (.tip 24) (.tip 47))))))))

private theorem left_ok : inspect base accept (tighten (fun _ => 1000000) 2 610000) left = true :=
  by decide +kernel

private theorem right_ok : inspect base accept (tighten (fun _ => 1000000) 3 610000) right = true :=
  by decide +kernel

private theorem upper_ok : inspect extra accept (fun _ => 1000000) upperTree = true :=
  by decide +kernel

private theorem cap {n : ℕ} (hn14 : 14 ≤ n) (p : ℕ) (_ : 0 < p) :
    low 9 1000000 n p ≤ 1000000 :=
  (Nat.sub_le _ _).trans (Nine.level_max ((show 9 ≤ 14 by decide).trans hn14) 1000000 p)

private theorem cap_one {n p : ℕ} (hn14 : 14 ≤ n) (hp : low 9 1000000 n p ≤ 610000)
    (q : ℕ) (hq : 0 < q) :
    low 9 1000000 n q ≤ tighten (fun _ => 1000000) p 610000 q := by
  unfold tighten
  split
  · rename_i heq
    subst q
    exact le_min (cap hn14 p hq) hp
  · exact cap hn14 q hq

theorem upper {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) {v : Quad}
    (hv : v ∈ excluded) :
    (v.map LastSeven.P75.m).dot (levels n) ≤ 222999000 ∨
    (v.map P85.m).dot (levels n) ≤ 201999000 := by
  have finish : ∀ {A r}, (levels n).LE A →
      Cut.holds r (levels n).a (levels n).b (levels n).d → accept A r = true →
      (v.map LastSeven.P75.m).dot (levels n) ≤ 222999000 ∨
      (v.map P85.m).dot (levels n) ≤ 201999000 := by
    intro A r hx hr h
    unfold accept at h
    have e := List.all_eq_true.mp h v hv
    simp only [Bool.or_eq_true] at e
    rcases e with h|h
    · exact Or.inl (test_le hx hr h)
    · exact Or.inr (test_le hx hr h)
  have he := base_holds hn hn14
  by_cases h2 : (levels n).a ≤ 610000
  · exact sound hn hn14 he finish (cap_one (p:=2) hn14 h2) left_ok
  by_cases h3 : (levels n).b ≤ 610000
  · exact sound hn hn14 he finish (cap_one (p:=3) hn14 h3) right_ok
  have hh := SumSharp.height_of_two_three hn hn14 (lt_of_not_ge h2) (lt_of_not_ge h3)
  exact sound hn hn14 (extra_holds hh hn14) finish (cap hn14) upper_ok

end Erdos699.Peaks.Eight.LastFive
