module

public import Erdos699.EightEarlyInterleave
public import Erdos699.EightEarlyFlatThreeRows
public import Erdos699.EightEarlyFlatThreePairs
public import Erdos699.EightEarlyFlatThreePoly87

/-!
# Exclusions from an arithmetic progression of three positions
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FlatThree
open Slots Nine Fourteen Grid
open LastFive (Branch)
open Interleave (test test_le inspect sound)

set_option exponentiation.threshold 1000000000
set_option maxRecDepth 60000
set_option Elab.async false
set_option maxHeartbeats 95000000

def excluded : List Quad := [⟨2,1,0,5⟩]

private def accept (U : Quad) (o : Interleave.Order) (r : Cut) : Bool :=
  excluded.all fun v => test (v.map P87.m) U o r 182999000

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
  (.pair 61 (.pair 40 (.tip 20) (.pair 8 (.pair 81 (.tip 49) (.pair 4 (.pair
  174 (.tip 49) (.pair 173 (.pair 176 (.tip 0) (.tip 0)) (.tip 49))) (.pair 171
  (.pair 161 (.pair 177 (.tip 0) (.tip 0)) (.tip 0)) (.pair 173 (.pair 172 (.pair
  176 (.tip 0) (.tip 0)) (.tip 0)) (.tip 49))))) (.pair 82 (.pair 35 (.tip 49)
  (.pair 124 (.pair 174 (.tip 49) (.tip 49)) (.three 49 615621 700077 565509 (.tip 49)
  (.tip 49) (.pair 160 (.tip 49) (.tip 49))))) (.pair 79 (.three 49 626871 700077 554259
  (.tip 49) (.tip 49) (.tip 49)) (.tip 49))))) (.pair 12 (.pair 0 (.pair 6 (.tip
  37) (.tip 37)) (.pair 43 (.pair 40 (.tip 48) (.pair 14 (.three 49 637169 679527
  564510 (.tip 49) (.tip 49) (.tip 49)) (.tip 49))) (.tip 48))) (.pair 18 (.pair 6
  (.tip 2) (.pair 36 (.tip 14) (.tip 14))) (.pair 155 (.tip 2) (.tip 18)))))

private def right : Branch :=
  (.pair 80 (.pair 40 (.tip 29) (.pair 91 (.pair 81 (.tip 49) (.pair 4 (.pair
  175 (.tip 49) (.pair 173 (.pair 163 (.pair 176 (.pair 172 (.tip 0) (.tip 0))
  (.pair 172 (.tip 0) (.tip 0))) (.pair 164 (.tip 0) (.tip 0))) (.three 49 578115
  700077 603014 (.tip 0) (.tip 49) (.tip 49)))) (.pair 171 (.pair 161 (.pair 177 (.tip
  0) (.tip 0)) (.pair 162 (.tip 0) (.tip 0))) (.pair 173 (.pair 163 (.pair 172
  (.pair 162 (.tip 0) (.pair 176 (.tip 0) (.tip 0))) (.tip 0)) (.tip 0)) (.tip
  49))))) (.pair 35 (.pair 23 (.three 49 578115 700077 603014 (.tip 29) (.tip 49) (.tip
  49)) (.three 49 578115 700077 603014 (.tip 29) (.tip 49) (.tip 49))) (.pair 83 (.pair
  174 (.pair 160 (.three 49 578115 700077 603014 (.tip 0) (.tip 49) (.tip 49)) (.three
  49 578115 700077 603014 (.pair 158 (.tip 0) (.tip 0)) (.tip 49) (.tip 49))) (.pair
  114 (.pair 169 (.three 49 578115 700077 603014 (.pair 167 (.pair 175 (.tip 0) (.pair
  166 (.pair 165 (.tip 0) (.tip 0)) (.tip 0))) (.pair 175 (.tip 0) (.pair 168
  (.tip 0) (.tip 0)))) (.tip 49) (.tip 49)) (.three 49 578115 700077 603014 (.pair 170
  (.tip 0) (.tip 0)) (.tip 49) (.tip 49))) (.three 49 578115 700077 603014 (.pair 26
  (.pair 158 (.tip 0) (.tip 0)) (.tip 0)) (.tip 49) (.tip 49)))) (.three 49 578115
  700077 603014 (.tip 29) (.tip 49) (.tip 49)))))) (.pair 21 (.pair 40 (.tip 29) (.tip
  49)) (.pair 34 (.pair 58 (.pair 50 (.tip 49) (.tip 49)) (.pair 54 (.tip 49)
  (.three 49 595359 682833 603014 (.tip 49) (.tip 49) (.tip 49)))) (.pair 97 (.tip 29)
  (.tip 29)))))

private def upperTree : Branch :=
  (.pair 61 (.pair 80 (.pair 40 (.pair 92 (.tip 29) (.tip 29)) (.pair 8 (.pair
  91 (.pair 81 (.tip 49) (.pair 4 (.pair 175 (.tip 49) (.pair 173 (.pair 163
  (.pair 176 (.pair 172 (.tip 0) (.tip 0)) (.pair 172 (.tip 0) (.tip 0))) (.pair
  164 (.tip 0) (.tip 0))) (.three 49 578115 700077 603014 (.tip 0) (.tip 49) (.tip
  49)))) (.pair 171 (.pair 161 (.pair 177 (.tip 0) (.tip 0)) (.pair 162 (.tip 0)
  (.tip 0))) (.pair 173 (.pair 163 (.pair 172 (.pair 162 (.tip 0) (.pair 176 (.tip
  0) (.tip 0))) (.tip 0)) (.tip 0)) (.tip 49))))) (.pair 35 (.pair 23 (.tip 49)
  (.three 49 578115 700077 603014 (.tip 29) (.tip 49) (.tip 49))) (.pair 83 (.pair 174
  (.pair 160 (.three 49 578115 700077 603014 (.tip 0) (.tip 49) (.tip 49)) (.pair 158
  (.three 49 578115 700077 603014 (.tip 0) (.tip 49) (.tip 49)) (.three 49 578115 700077
  603014 (.tip 0) (.tip 49) (.tip 49)))) (.pair 114 (.pair 169 (.pair 167 (.three 49
  578115 700077 603014 (.pair 175 (.tip 0) (.pair 166 (.pair 165 (.tip 0) (.tip 0))
  (.tip 0))) (.tip 49) (.tip 49)) (.three 49 578115 700077 603014 (.pair 175 (.tip 0)
  (.pair 168 (.tip 0) (.tip 0))) (.tip 49) (.tip 49))) (.three 49 578115 700077 603014
  (.pair 170 (.tip 0) (.tip 0)) (.tip 49) (.tip 49))) (.pair 26 (.three 49 578115
  700077 603014 (.pair 158 (.tip 0) (.tip 0)) (.tip 49) (.tip 49)) (.tip 49)))) (.three
  49 578115 700077 603014 (.tip 29) (.tip 49) (.tip 49))))) (.pair 82 (.pair 35 (.three
  49 578115 700077 603014 (.pair 46 (.tip 29) (.tip 29)) (.tip 49) (.tip 49)) (.pair
  83 (.three 49 578115 700077 603014 (.pair 114 (.pair 174 (.pair 160 (.tip 0) (.tip
  0)) (.pair 169 (.pair 91 (.tip 0) (.pair 167 (.pair 175 (.tip 0) (.pair 166
  (.pair 165 (.tip 0) (.tip 0)) (.tip 0))) (.pair 175 (.tip 0) (.pair 168 (.tip
  0) (.tip 0))))) (.pair 170 (.tip 0) (.tip 0)))) (.pair 160 (.tip 0) (.pair 26
  (.pair 174 (.pair 158 (.tip 0) (.tip 0)) (.pair 158 (.tip 0) (.tip 0))) (.pair
  158 (.tip 0) (.tip 0))))) (.tip 49) (.pair 124 (.pair 174 (.tip 49) (.tip 49))
  (.three 49 619114 700077 562016 (.tip 49) (.tip 49) (.pair 160 (.tip 49) (.tip 49)))))
  (.three 49 578115 700077 603014 (.tip 29) (.tip 49) (.tip 49)))) (.three 49 586847 691345
  603014 (.pair 23 (.tip 29) (.pair 83 (.pair 35 (.tip 49) (.tip 49)) (.pair 35
  (.tip 29) (.tip 49)))) (.tip 49) (.pair 79 (.tip 49) (.tip 49)))))) (.pair 21 (.pair
  40 (.pair 68 (.tip 29) (.pair 93 (.tip 29) (.tip 29))) (.three 49 620042 658151
  603014 (.tip 49) (.tip 49) (.tip 49))) (.pair 34 (.pair 186 (.three 49 620042 658151
  603014 (.tip 49) (.pair 195 (.tip 49) (.tip 49)) (.tip 49)) (.pair 206 (.three 49
  637169 641023 603014 (.tip 49) (.pair 195 (.tip 29) (.pair 182 (.tip 0) (.tip 15)))
  (.tip 49)) (.pair 195 (.tip 49) (.pair 208 (.three 49 627497 650696 603014 (.tip 49)
  (.tip 49) (.tip 49)) (.three 49 637169 641023 603014 (.tip 49) (.pair 190 (.pair 188
  (.tip 15) (.tip 15)) (.pair 189 (.pair 202 (.tip 0) (.tip 0)) (.tip 0))) (.tip
  49)))))) (.pair 97 (.pair 33 (.pair 206 (.pair 195 (.tip 29) (.pair 182 (.tip 0)
  (.tip 15))) (.pair 195 (.tip 29) (.pair 157 (.pair 190 (.tip 15) (.pair 189 (.tip
  0) (.tip 0))) (.tip 0)))) (.tip 29)) (.tip 29))))) (.pair 207 (.pair 12 (.pair 95
  (.pair 6 (.tip 38) (.tip 38)) (.pair 40 (.pair 99 (.pair 37 (.pair 0 (.three
  7 640493 791159 835245 (.tip 13) (.tip 13) (.three 26 634377 803894 816527 (.tip 7)
  (.tip 7) (.pair 156 (.tip 0) (.tip 1)))) (.pair 159 (.pair 156 (.three 48 808835
  591470 525327 (.tip 48) (.tip 0) (.tip 48)) (.tip 1)) (.pair 74 (.pair 156 (.tip
  48) (.tip 1)) (.pair 156 (.three 48 802621 597685 525327 (.tip 48) (.tip 48) (.tip
  48)) (.tip 1))))) (.tip 38)) (.tip 1)) (.pair 43 (.pair 99 (.pair 14 (.three 49
  637169 646472 597565 (.tip 49) (.tip 49) (.tip 49)) (.three 49 637169 641023 603014 (.tip
  49) (.pair 156 (.three 48 790419 609886 525327 (.tip 1) (.tip 48) (.tip 48)) (.tip
  1)) (.tip 49))) (.three 49 637169 641023 603014 (.tip 49) (.tip 1) (.tip 49))) (.pair
  99 (.pair 37 (.tip 48) (.tip 8)) (.tip 1))))) (.pair 18 (.pair 99 (.pair 6
  (.tip 2) (.pair 36 (.three 28 599513 782363 859471 (.tip 14) (.tip 38) (.three 26
  633533 804372 816894 (.tip 3) (.tip 13) (.tip 16))) (.three 35 580227 842538 852526 (.tip
  40) (.tip 38) (.pair 69 (.tip 39) (.tip 0))))) (.tip 1)) (.pair 39 (.pair 155
  (.tip 2) (.tip 18)) (.tip 2)))) (.pair 21 (.pair 40 (.pair 92 (.tip 29) (.tip
  29)) (.three 49 631547 646646 603014 (.tip 49) (.tip 49) (.tip 49))) (.pair 34 (.pair
  198 (.three 49 631547 646646 603014 (.tip 49) (.pair 195 (.tip 29) (.pair 180 (.tip
  49) (.pair 182 (.pair 199 (.tip 49) (.tip 49)) (.tip 49)))) (.tip 49)) (.pair 206
  (.pair 195 (.tip 49) (.three 49 637169 641023 603014 (.tip 49) (.pair 199 (.tip 0)
  (.tip 15)) (.tip 49))) (.pair 195 (.tip 49) (.pair 210 (.three 49 633136 645057 603014
  (.tip 49) (.pair 188 (.tip 49) (.tip 49)) (.tip 49)) (.three 49 637169 641023 603014
  (.tip 49) (.pair 190 (.pair 188 (.tip 15) (.tip 15)) (.pair 189 (.pair 202 (.tip
  0) (.tip 0)) (.tip 0))) (.tip 49)))))) (.pair 97 (.pair 33 (.pair 206 (.pair 195
  (.tip 29) (.pair 182 (.pair 180 (.tip 0) (.tip 0)) (.tip 15))) (.pair 195 (.tip
  29) (.pair 157 (.pair 190 (.tip 15) (.pair 189 (.tip 0) (.tip 0))) (.tip 0))))
  (.tip 29)) (.tip 29))))))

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

private theorem info : ∀ v ∈ excluded, v.c + v.a = 2*v.b ∧ v.c ≠ v.a ∧
    (v.map P87.m).sum ≤ 444 := by decide +kernel

private theorem upper {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) {v : Quad}
    (hv : v ∈ excluded)
    (hr : ∀ i, Interleave.Condition (rows i).1 (rows i).2 (levels n)) :
    (v.map P87.m).dot (levels n) ≤ 182999000 := by
  have finish : ∀ {A o r}, (levels n).LE A →
      Interleave.Condition o r (levels n) → accept A o r = true →
      (v.map P87.m).dot (levels n) ≤ 182999000 := by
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
  obtain ⟨F,hF,hb,hv⟩ := P87.witness hij hj (large hij hj hbad)
  have hl := numerical (M:=444) (E:=183) (C:=5899) hij hj hbad ht hd hF hb hv
    (by decide +kernel) (by decide) (by decide +kernel)
  omega

end Erdos699.Peaks.Eight.FlatThree
