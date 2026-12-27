module

public import Erdos699.EightEarlyInterleave
public import Erdos699.EightEarlyEndSixRows
public import Erdos699.EightEarlyEndSixPairs
public import Erdos699.EightEarlyEndSixPoly83

/-!
# Exclusions from an arithmetic progression of three positions
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.EndSix
open Slots Nine Fourteen Grid
open LastFive (Branch)
open Interleave (test test_le inspect sound)

set_option exponentiation.threshold 1000000000
set_option maxRecDepth 60000
set_option Elab.async false
set_option maxHeartbeats 95000000

def excluded : List Quad := [⟨0,6,2,1⟩]

private def accept (U : Quad) (o : Interleave.Order) (r : Cut) : Bool :=
  excluded.all fun v => test (v.map P83.m) U o r 209999000

private def base := Grid.edges ++ pairs

private theorem base_hold {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    Fourteen.Holds n base :=
  holds_append (Grid.edges_hold hn hn14) (pairs_verified hn hn14)

private def extra := base ++ TailPairs.edges ++ FinalPairs.edges

private theorem lower_height {h H n : ℕ} (hH : h ≤ H) (hn : 2^H ≤ n) : 2^h ≤ n :=
  (Nat.pow_le_pow_right (by decide : 0 < 2) hH).trans hn

private theorem extra_holds {n : ℕ} (hn : 2^475000000 ≤ n) (hn14 : 14 ≤ n) :
    Fourteen.Holds n extra :=
  holds_append (holds_append (base_hold
    (lower_height (by decide : 100000000 ≤ 475000000) hn)
    hn14) (TailPairs.verified hn hn14)) (FinalPairs.verified hn hn14)

private def left : Branch :=
  (.pair 40 (.pair 68 (.pair 143 (.pair 119 (.tip 2) (.tip 36)) (.tip 45)) (.pair
  67 (.pair 93 (.tip 49) (.tip 49)) (.tip 45))) (.pair 61 (.pair 81 (.tip 48)
  (.pair 4 (.three 54 588787 670246 432988 (.tip 0) (.tip 50) (.tip 50)) (.pair 8
  (.tip 54) (.tip 54)))) (.pair 12 (.tip 48) (.tip 48))))

private def right : Branch :=
  (.pair 21 (.pair 40 (.pair 94 (.pair 68 (.tip 49) (.tip 49)) (.pair 93 (.tip
  49) (.three 48 758152 533472 357614 (.tip 48) (.tip 49) (.tip 49)))) (.pair 35 (.three
  50 617996 650510 425530 (.tip 54) (.tip 48) (.tip 48)) (.pair 91 (.pair 4 (.three
  54 588787 670246 432988 (.tip 0) (.tip 50) (.tip 50)) (.pair 107 (.tip 54) (.tip
  54))) (.pair 83 (.three 54 588787 670246 432988 (.tip 0) (.tip 50) (.tip 50)) (.tip
  50))))) (.pair 80 (.pair 91 (.pair 4 (.three 54 588787 670246 432988 (.tip 0) (.tip
  50) (.tip 50)) (.pair 107 (.tip 54) (.tip 54))) (.pair 83 (.three 54 588787 670246
  432988 (.tip 0) (.tip 50) (.tip 50)) (.three 54 588787 670246 432988 (.tip 0) (.tip
  50) (.tip 50)))) (.pair 34 (.pair 50 (.three 54 601988 657045 432988 (.tip 54) (.tip
  50) (.tip 50)) (.pair 52 (.three 50 625311 643195 425530 (.tip 50) (.tip 29) (.tip
  50)) (.three 52 627903 631202 407765 (.three 54 593490 665543 432988 (.tip 54) (.tip 50)
  (.tip 50)) (.pair 157 (.three 56 659321 603017 391424 (.tip 55) (.tip 29) (.tip 56))
  (.tip 55)) (.tip 55)))) (.pair 101 (.pair 157 (.three 56 659321 603017 391424 (.tip 55)
  (.tip 29) (.tip 56)) (.pair 156 (.tip 55) (.three 51 634004 621502 401912 (.tip 52)
  (.three 53 651309 613222 396225 (.tip 55) (.three 53 655449 609082 396225 (.tip 53) (.three
  56 656431 605907 391424 (.tip 53) (.tip 56) (.tip 56)) (.tip 53)) (.tip 53)) (.tip
  55)))) (.pair 163 (.pair 157 (.three 55 647683 617288 401187 (.tip 52) (.tip 53) (.tip
  55)) (.pair 161 (.pair 156 (.tip 55) (.three 51 634004 621502 401912 (.tip 52) (.three
  53 651309 613222 396225 (.tip 55) (.three 53 655449 609082 396225 (.tip 53) (.three 56
  656431 605907 391424 (.tip 53) (.tip 56) (.tip 56)) (.tip 53)) (.tip 53)) (.tip 55)))
  (.pair 156 (.tip 56) (.pair 159 (.pair 158 (.pair 162 (.tip 56) (.tip 0)) (.tip
  0)) (.pair 162 (.tip 0) (.tip 0)))))) (.pair 97 (.pair 157 (.tip 0) (.tip 0))
  (.pair 160 (.pair 159 (.tip 0) (.tip 47)) (.tip 47))))))))

private def upperTree : Branch :=
  (.pair 181 (.pair 40 (.pair 94 (.pair 68 (.pair 143 (.pair 119 (.tip 2) (.tip
  2)) (.tip 45)) (.pair 67 (.pair 93 (.three 49 817012 471456 304567 (.tip 48) (.tip
  38) (.tip 49)) (.three 48 758152 533472 357614 (.tip 48) (.tip 49) (.tip 49))) (.pair
  155 (.three 49 837804 450665 304567 (.tip 45) (.tip 40) (.tip 49)) (.tip 18)))) (.pair
  99 (.pair 67 (.pair 0 (.pair 93 (.three 49 817012 471456 304567 (.tip 48) (.tip
  38) (.tip 49)) (.three 48 758542 533082 357614 (.tip 48) (.tip 49) (.tip 49))) (.three
  48 742028 549597 357614 (.tip 55) (.tip 48) (.tip 48))) (.pair 155 (.pair 69 (.tip
  45) (.three 49 825419 463050 304567 (.tip 49) (.tip 38) (.tip 49))) (.tip 16))) (.pair
  21 (.pair 0 (.pair 93 (.three 49 817012 471456 304567 (.tip 48) (.tip 49) (.tip
  49)) (.three 48 758542 533082 357614 (.tip 48) (.tip 49) (.tip 49))) (.three 48 742028
  549597 357614 (.tip 1) (.tip 1) (.tip 48))) (.tip 1)))) (.pair 37 (.pair 35 (.pair
  61 (.three 50 617996 650510 425530 (.tip 54) (.tip 48) (.tip 48)) (.pair 99 (.three
  55 647526 617445 401187 (.tip 50) (.tip 48) (.tip 48)) (.three 55 647526 617445 401187
  (.tip 1) (.tip 48) (.tip 48)))) (.pair 41 (.pair 91 (.pair 4 (.pair 124 (.three
  54 588787 670246 432988 (.tip 0) (.tip 50) (.tip 50)) (.three 54 588787 670246 432988
  (.tip 0) (.tip 50) (.tip 50))) (.pair 8 (.tip 54) (.tip 54))) (.pair 83 (.pair
  88 (.three 54 588787 670246 432988 (.tip 0) (.tip 50) (.tip 50)) (.three 54 588787
  670246 432988 (.tip 0) (.tip 50) (.tip 50))) (.three 54 588787 670246 432988 (.tip 0)
  (.tip 50) (.tip 50)))) (.pair 193 (.tip 1) (.tip 50)))) (.pair 99 (.tip 48) (.tip
  48)))) (.pair 80 (.pair 61 (.pair 91 (.pair 4 (.pair 124 (.three 54 588787 670246
  432988 (.tip 0) (.tip 50) (.tip 50)) (.tip 50)) (.pair 8 (.tip 54) (.tip 54)))
  (.pair 83 (.pair 88 (.three 54 588787 670246 432988 (.tip 0) (.tip 50) (.tip 50))
  (.three 54 588787 670246 432988 (.tip 0) (.tip 50) (.tip 50))) (.three 54 588787 670246
  432988 (.tip 0) (.tip 50) (.tip 50)))) (.pair 37 (.pair 99 (.tip 50) (.tip 1))
  (.tip 1))) (.pair 193 (.pair 37 (.three 54 596557 662477 432988 (.tip 1) (.tip 1)
  (.tip 50)) (.tip 1)) (.pair 34 (.pair 172 (.three 54 596557 662477 432988 (.tip 54)
  (.tip 50) (.tip 50)) (.pair 192 (.three 50 621889 646617 425530 (.tip 54) (.three 55
  647828 617144 401187 (.tip 52) (.tip 53) (.tip 55)) (.tip 50)) (.pair 194 (.three 50
  621889 646617 425530 (.tip 54) (.three 55 647828 617144 401187 (.tip 52) (.tip 53) (.tip
  55)) (.tip 50)) (.three 52 627903 631202 407765 (.pair 196 (.tip 50) (.pair 176 (.tip
  50) (.three 50 612158 656347 425530 (.tip 54) (.tip 50) (.tip 50)))) (.pair 188 (.tip
  55) (.pair 175 (.pair 174 (.tip 55) (.three 53 652905 611626 396225 (.three 51 634004
  621502 401912 (.tip 52) (.tip 55) (.tip 55)) (.pair 176 (.tip 53) (.pair 170 (.tip
  53) (.three 56 659321 603017 391424 (.tip 53) (.tip 0) (.tip 56)))) (.tip 53))) (.pair
  176 (.tip 55) (.three 55 647027 617944 401187 (.three 51 634004 621502 401912 (.tip 52)
  (.tip 55) (.tip 55)) (.three 53 653436 611095 396225 (.tip 55) (.tip 53) (.tip 53))
  (.tip 55))))) (.tip 55))))) (.pair 97 (.pair 192 (.three 53 651193 613338 396225 (.tip 55)
  (.tip 53) (.tip 53)) (.pair 175 (.pair 188 (.three 53 651193 613338 396225 (.tip 55)
  (.tip 53) (.tip 53)) (.pair 174 (.tip 55) (.three 55 648751 616221 401187 (.three 51
  633364 622142 401912 (.tip 52) (.tip 55) (.tip 55)) (.pair 176 (.tip 53) (.three 56
  659299 603039 391424 (.tip 53) (.tip 56) (.tip 56))) (.tip 55)))) (.pair 33 (.pair 156
  (.pair 176 (.three 51 634004 621502 401912 (.tip 52) (.tip 55) (.tip 55)) (.three 51
  634004 621502 401912 (.tip 52) (.three 53 651657 612874 396225 (.tip 55) (.three 53 655971
  608560 396225 (.tip 53) (.three 56 657032 605307 391424 (.tip 53) (.tip 56) (.tip 56))
  (.tip 53)) (.tip 53)) (.tip 55))) (.three 51 634004 621502 401912 (.tip 52) (.tip 55)
  (.tip 55))) (.pair 161 (.pair 156 (.three 51 634004 621502 401912 (.tip 52) (.tip 55)
  (.tip 55)) (.three 51 634004 621502 401912 (.tip 52) (.pair 157 (.tip 55) (.three 53
  651309 613222 396225 (.tip 55) (.three 53 655449 609082 396225 (.tip 53) (.three 56 656431
  605907 391424 (.tip 53) (.tip 56) (.tip 56)) (.tip 53)) (.tip 53))) (.tip 55))) (.pair
  156 (.tip 56) (.pair 159 (.pair 157 (.tip 56) (.pair 158 (.pair 162 (.tip 56)
  (.tip 0)) (.tip 0))) (.pair 163 (.pair 162 (.tip 0) (.tip 0)) (.tip 0)))))))) (.pair
  175 (.tip 55) (.pair 163 (.pair 161 (.three 51 634004 621502 401912 (.tip 52) (.tip
  55) (.tip 55)) (.tip 56)) (.pair 160 (.pair 159 (.tip 0) (.tip 47)) (.tip 47)))))))))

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

private theorem info : ∀ v ∈ excluded, v.c + v.a = 2*v.d ∧ v.c ≠ v.a ∧
    (v.map P83.m).sum ≤ 521 := by decide +kernel

private theorem upper {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) {v : Quad}
    (hv : v ∈ excluded)
    (hr : ∀ i, Interleave.Condition (rows i).1 (rows i).2 (levels n)) :
    (v.map P83.m).dot (levels n) ≤ 209999000 := by
  have finish : ∀ {A o r}, (levels n).LE A →
      Interleave.Condition o r (levels n) → accept A o r = true →
      (v.map P83.m).dot (levels n) ≤ 209999000 := by
    intro A o r hx ht h
    unfold accept at h
    exact test_le hx ht (List.all_eq_true.mp h v hv)
  have he := base_hold hn hn14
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
  obtain ⟨F,hF,hb,hv⟩ := P83.witness hij hj
  have hl := numerical (M:=521) (E:=210) (C:=5698) hij hj hbad ht hd hF hb hv
    (by decide +kernel) (by decide) (by decide +kernel)
  omega

end Erdos699.Peaks.Eight.EndSix
