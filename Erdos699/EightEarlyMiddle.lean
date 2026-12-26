module

public import Erdos699.EightEarlyMiddleTree
public import Erdos699.EightEarlyMiddleRows
public import Erdos699.EightEarlySevenPoly75

/-!
# Exclusions from an arithmetic progression of three positions
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.MiddleTwo
open Slots Nine Fourteen Grid
open LastFive (Branch test test_le)

set_option exponentiation.threshold 1000000000
set_option maxRecDepth 60000
set_option maxHeartbeats 20000000

def excluded : List Quad := [⟨1,0,7,2⟩,⟨1,2,7,0⟩]

private def accept (U : Quad) (r : Cut) : Bool :=
  excluded.all fun v => test (v.map LastSeven.P75.m) U r 222999000

private def base := Grid.edges

private def extra := base ++ TailPairs.edges ++ FinalPairs.edges

private theorem lower_height {h H n : ℕ} (hH : h ≤ H) (hn : 2^H ≤ n) : 2^h ≤ n :=
  (Nat.pow_le_pow_right (by decide : 0 < 2) hH).trans hn

private theorem extra_holds {n : ℕ} (hn : 2^475000000 ≤ n) (hn14 : 14 ≤ n) :
    Fourteen.Holds n extra :=
  holds_append (holds_append (Grid.edges_hold
    (lower_height (by decide : 100000000 ≤ 475000000) hn)
    hn14) (TailPairs.verified hn hn14)) (FinalPairs.verified hn hn14)

private def left : Branch :=
  (.pair 40 (.pair 155 (.pair 143 (.pair 68 (.three 48 510621 785961 767035 (.pair 119
  (.three 48 460931 835650 767035 (.pair 141 (.three 48 438670 857912 767035 (.tip 48) (.tip
  48) (.tip 48)) (.tip 48)) (.tip 48) (.tip 48)) (.tip 48)) (.pair 119 (.three 49
  531491 707452 642904 (.tip 48) (.three 50 588822 669701 593102 (.tip 49) (.tip 50) (.tip
  50)) (.tip 49)) (.three 49 531491 707452 642904 (.tip 48) (.tip 50) (.tip 49))) (.tip
  48)) (.three 48 510621 785961 767035 (.tip 48) (.three 49 531491 707452 642904 (.tip 48)
  (.tip 50) (.tip 49)) (.tip 48))) (.pair 67 (.three 49 513007 725936 642904 (.tip 48)
  (.tip 49) (.tip 49)) (.three 48 474233 822349 767035 (.pair 153 (.tip 48) (.tip 48))
  (.three 49 513297 725646 642904 (.tip 48) (.tip 49) (.tip 49)) (.tip 48)))) (.pair 18
  (.tip 48) (.three 49 519135 725936 636777 (.tip 48) (.tip 49) (.tip 49)))) (.pair 12
  (.pair 79 (.tip 50) (.tip 48)) (.three 49 513007 725936 642904 (.tip 48) (.tip 49)
  (.tip 49))))

private def right : Branch :=
  (.pair 21 (.pair 40 (.pair 94 (.pair 68 (.tip 20) (.tip 23)) (.tip 29)) (.tip
  29)) (.pair 80 (.tip 29) (.pair 97 (.pair 34 (.tip 29) (.tip 29)) (.pair 34
  (.tip 29) (.tip 29)))))

private def upperTree : Branch :=
  (.pair 185 (.pair 40 (.pair 155 (.pair 94 (.pair 143 (.pair 68 (.three 49 513007
  725936 642904 (.pair 119 (.three 48 462124 834457 767035 (.pair 141 (.three 48 439266 857315
  767035 (.tip 48) (.tip 48) (.tip 48)) (.tip 48)) (.tip 48) (.tip 48)) (.tip 48))
  (.pair 119 (.three 50 588822 669701 593102 (.tip 49) (.tip 50) (.tip 50)) (.three 50
  588822 669701 593102 (.tip 49) (.tip 50) (.tip 50))) (.tip 50)) (.three 49 513007 725936
  642904 (.tip 48) (.tip 50) (.tip 50))) (.pair 12 (.three 49 515484 723459 642904 (.tip
  48) (.tip 50) (.tip 50)) (.three 48 486331 814342 762945 (.pair 153 (.tip 48) (.tip
  48)) (.three 49 527353 711590 642904 (.tip 48) (.tip 50) (.tip 50)) (.three 49 513007
  725936 642904 (.tip 48) (.tip 50) (.tip 50))))) (.pair 99 (.three 49 513007 725936 642904
  (.pair 67 (.tip 48) (.three 48 430483 866098 767035 (.tip 48) (.tip 48) (.tip 48)))
  (.three 50 604349 654175 593102 (.tip 49) (.tip 50) (.tip 50)) (.pair 67 (.tip 50)
  (.tip 50))) (.three 50 609394 649130 593102 (.tip 49) (.tip 50) (.tip 50)))) (.pair 69
  (.pair 18 (.three 49 536691 725936 619221 (.tip 48) (.tip 50) (.tip 50)) (.three 49
  536691 725936 619221 (.tip 48) (.tip 50) (.tip 50))) (.three 49 549617 725936 606294 (.tip
  48) (.tip 50) (.tip 50)))) (.pair 61 (.tip 50) (.pair 12 (.three 49 549617 707606
  624624 (.tip 48) (.tip 50) (.tip 50)) (.pair 69 (.three 49 522963 725936 632949 (.tip
  48) (.tip 50) (.pair 18 (.tip 50) (.tip 50))) (.three 49 549617 725936 606294 (.tip
  48) (.tip 50) (.tip 50)))))) (.pair 21 (.pair 40 (.pair 94 (.pair 6 (.pair 119
  (.three 50 589355 669168 593102 (.tip 49) (.tip 50) (.tip 50)) (.tip 50)) (.pair 95
  (.tip 50) (.tip 50))) (.three 50 626759 631764 593102 (.tip 50) (.pair 93 (.tip 29)
  (.tip 29)) (.tip 50))) (.pair 81 (.tip 50) (.tip 50))) (.pair 80 (.tip 50) (.pair
  97 (.pair 33 (.pair 173 (.tip 50) (.pair 166 (.tip 50) (.pair 164 (.tip 50)
  (.tip 50)))) (.pair 173 (.tip 29) (.pair 34 (.tip 29) (.tip 24)))) (.pair 173 (.tip
  29) (.pair 34 (.tip 29) (.tip 47)))))))

private theorem left_ok : inspect rows base accept (tighten (fun _ => 1000000) 2 610000) left = true :=
  by decide +kernel

private theorem right_ok : inspect rows base accept (tighten (fun _ => 1000000) 3 610000) right = true :=
  by decide +kernel

private theorem upper_ok : inspect rows extra accept (fun _ => 1000000) upperTree = true :=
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

private theorem info : ∀ v ∈ excluded, v.b + v.d = 2*v.a ∧ v.b ≠ v.d ∧
    (v.map LastSeven.P75.m).sum ≤ 542 := by decide +kernel

private theorem upper {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) {v : Quad}
    (hv : v ∈ excluded)
    (hr : Valid rows (levels n).a (levels n).b (levels n).d) :
    (v.map LastSeven.P75.m).dot (levels n) ≤ 222999000 := by
  have finish : ∀ {A r}, (levels n).LE A →
      Cut.holds r (levels n).a (levels n).b (levels n).d → accept A r = true →
      (v.map LastSeven.P75.m).dot (levels n) ≤ 222999000 := by
    intro A r hx ht h
    unfold accept at h
    exact test_le hx ht (List.all_eq_true.mp h v hv)
  have he := Grid.edges_hold hn hn14
  by_cases h2 : (levels n).a ≤ 610000
  · exact sound hr he finish (cap_one (p:=2) hn14 h2) left_ok
  by_cases h3 : (levels n).b ≤ 610000
  · exact sound hr he finish (cap_one (p:=3) hn14 h3) right_ok
  have hh := SumSharp.height_of_two_three hn hn14 (lt_of_not_ge h2) (lt_of_not_ge h3)
  exact sound hr (extra_holds hh hn14) finish (cap hn14) upper_ok

theorem impossible {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    {pos : ℕ → ℕ} (ht : ∀ p, pos p < 8) (hd : ∀ p, top n 8 p ∣ n-pos p)
    (h : Quad.pack pos ∈ excluded) : False := by
  obtain ⟨hap,hne,hsmall⟩ := info _ h
  have hr := rows_hold hij hj hbad ht hd hap hne
  have hu := upper (large hij hj hbad) (by omega) h hr
  obtain ⟨F,hF,hb,hv⟩ := LastSeven.P75.witness hij hj
  have hl := numerical (M:=542) (E:=223) (C:=5669) hij hj hbad ht hd hF hb hv
    (by decide +kernel) (by decide) (by decide +kernel)
  omega

end Erdos699.Peaks.Eight.MiddleTwo
