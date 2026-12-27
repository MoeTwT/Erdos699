module

public import Erdos699.EightFirst
public import Erdos699.EightEarlyInterleave
public import Erdos699.EightEarlySides2016UpperPairs
public import Erdos699.EightEarlySides2016Rows
public import Erdos699.EightEarlySides2016Pairs
public import Erdos699.EightEarlySides2016Poly101

/-!
# Exclusions from estimates for distinct positions
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Sides2016
open Slots Nine Fourteen Grid
open LastFive (Branch)
open Interleave (test test_le inspect sound)

set_option exponentiation.threshold 1000000000
set_option maxRecDepth 60000
set_option Elab.async false
set_option maxHeartbeats 95000000

def excluded : List Quad := [⟨2,0,1,6⟩]

private def accept (U : Quad) (o : Interleave.Order) (r : Cut) : Bool :=
  excluded.all fun v => test (v.map P101.m) U o r 230999000

private def base := Grid.edges ++ pairs

private theorem base_hold {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    Fourteen.Holds n base :=
  holds_append (Grid.edges_hold hn hn14) (pairs_verified hn hn14)

private def extra := base ++ TailPairs.edges ++ FinalPairs.edges ++ Sides2016Upper.pairs

private theorem lower_height {h H n : ℕ} (hH : h ≤ H) (hn : 2^H ≤ n) : 2^h ≤ n :=
  (Nat.pow_le_pow_right (by decide : 0 < 2) hH).trans hn

private theorem extra_holds {n : ℕ} (hn : 2^475000000 ≤ n) (hn14 : 14 ≤ n) :
    Fourteen.Holds n extra :=
  holds_append (holds_append (holds_append (base_hold
    (lower_height (by decide : 100000000 ≤ 475000000) hn)
    hn14) (TailPairs.verified hn hn14)) (FinalPairs.verified hn hn14)) (Sides2016Upper.pairs_verified hn hn14)

private def left : Branch :=
  (.pair 61 (.pair 40 (.tip 20) (.pair 8 (.pair 35 (.tip 0) (.tip 0)) (.pair
  82 (.tip 0) (.tip 0)))) (.pair 12 (.pair 40 (.pair 68 (.tip 37) (.pair 93
  (.tip 37) (.tip 3))) (.pair 43 (.pair 160 (.tip 0) (.tip 0)) (.tip 0))) (.pair
  18 (.pair 36 (.tip 2) (.three 37 543011 842193 932330 (.tip 27) (.tip 37) (.three
  5 549046 870343 863168 (.tip 27) (.tip 37) (.tip 45)))) (.pair 155 (.three 25 533510
  881626 854411 (.tip 40) (.tip 2) (.tip 45)) (.tip 18)))))

private def right : Branch :=
  (.pair 80 (.pair 40 (.tip 29) (.pair 91 (.pair 4 (.tip 0) (.pair 8 (.tip
  0) (.tip 0))) (.pair 35 (.tip 29) (.pair 83 (.tip 0) (.tip 29))))) (.pair 21
  (.tip 29) (.pair 34 (.tip 29) (.tip 29))))

private def upperTree : Branch :=
  (.pair 61 (.pair 80 (.pair 40 (.tip 29) (.pair 8 (.pair 91 (.pair 4 (.tip
  0) (.tip 0)) (.pair 35 (.tip 29) (.tip 29))) (.pair 82 (.pair 35 (.tip 29)
  (.pair 83 (.pair 124 (.pair 114 (.tip 0) (.tip 0)) (.pair 157 (.pair 114 (.tip
  0) (.tip 0)) (.tip 0))) (.tip 29))) (.pair 79 (.pair 23 (.pair 46 (.tip 29)
  (.tip 29)) (.pair 157 (.tip 29) (.tip 29))) (.pair 21 (.pair 46 (.tip 29) (.pair
  158 (.tip 29) (.pair 41 (.tip 29) (.tip 29)))) (.pair 158 (.tip 29) (.tip 29)))))))
  (.pair 21 (.pair 40 (.tip 29) (.pair 3 (.tip 29) (.tip 29))) (.pair 97 (.pair
  34 (.pair 171 (.pair 185 (.pair 180 (.tip 29) (.pair 156 (.tip 0) (.pair 161
  (.pair 159 (.tip 0) (.tip 0)) (.tip 0)))) (.pair 180 (.tip 29) (.pair 190 (.pair
  165 (.tip 0) (.pair 200 (.tip 0) (.tip 0))) (.pair 199 (.tip 0) (.pair 201
  (.tip 0) (.tip 0)))))) (.pair 191 (.pair 180 (.tip 29) (.pair 167 (.pair 184 (.pair
  199 (.tip 0) (.pair 202 (.tip 0) (.tip 0))) (.pair 189 (.tip 0) (.tip 0)))
  (.tip 15))) (.pair 170 (.tip 29) (.pair 180 (.tip 29) (.pair 175 (.tip 15) (.tip
  0)))))) (.pair 33 (.pair 191 (.tip 29) (.tip 29)) (.tip 29))) (.tip 29)))) (.pair 192
  (.pair 12 (.pair 95 (.three 13 629225 759720 877551 (.tip 36) (.tip 1) (.tip 38))
  (.pair 43 (.pair 40 (.pair 99 (.tip 13) (.tip 1)) (.pair 160 (.pair 162 (.tip
  0) (.tip 1)) (.tip 1))) (.pair 99 (.pair 37 (.pair 0 (.tip 0) (.pair 72
  (.tip 1) (.pair 84 (.tip 1) (.three 0 646729 818786 813717 (.tip 0) (.tip 1)
  (.three 0 646729 820035 812467 (.tip 0) (.tip 1) (.tip 1)))))) (.tip 38)) (.tip 1))))
  (.pair 18 (.pair 99 (.pair 6 (.tip 2) (.pair 67 (.three 28 599513 782363 859471
  (.tip 14) (.tip 38) (.tip 0)) (.three 35 580227 842538 852526 (.tip 40) (.tip 38)
  (.pair 69 (.pair 36 (.tip 0) (.three 39 547443 894583 819664 (.tip 39) (.tip 0)
  (.three 4 538597 904562 798146 (.tip 39) (.tip 39) (.pair 39 (.tip 39) (.tip 4)))))
  (.tip 0))))) (.tip 1)) (.pair 44 (.pair 155 (.three 43 550895 865793 890437 (.tip 40)
  (.tip 2) (.tip 45)) (.pair 129 (.tip 18) (.tip 18))) (.tip 2)))) (.pair 21 (.pair
  40 (.tip 29) (.tip 29)) (.pair 97 (.pair 33 (.pair 191 (.pair 171 (.pair 180
  (.tip 29) (.pair 185 (.pair 162 (.pair 161 (.pair 159 (.tip 0) (.tip 0)) (.pair
  182 (.tip 0) (.tip 0))) (.pair 182 (.pair 198 (.tip 0) (.tip 0)) (.tip 0)))
  (.pair 165 (.tip 0) (.pair 190 (.pair 200 (.tip 0) (.tip 0)) (.pair 199 (.tip
  0) (.pair 201 (.tip 0) (.tip 0))))))) (.pair 180 (.tip 29) (.pair 165 (.tip 0)
  (.pair 167 (.pair 184 (.pair 199 (.tip 0) (.pair 202 (.tip 0) (.tip 0))) (.pair
  189 (.tip 0) (.tip 0))) (.tip 15))))) (.pair 183 (.pair 180 (.tip 29) (.pair 190
  (.tip 0) (.tip 0))) (.pair 180 (.tip 29) (.pair 195 (.tip 15) (.pair 34 (.tip
  15) (.tip 15)))))) (.pair 34 (.tip 29) (.tip 29))) (.tip 29)))))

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

private theorem info : ∀ v ∈ excluded,
    (v.map P101.m).sum ≤ 556 := by decide +kernel

private theorem upper {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) {v : Quad}
    (hv : v ∈ excluded)
    (hr : ∀ i, Interleave.Condition (rows i).1 (rows i).2 (levels n)) :
    (v.map P101.m).dot (levels n) ≤ 230999000 := by
  have finish : ∀ {A o r}, (levels n).LE A →
      Interleave.Condition o r (levels n) → accept A o r = true →
      (v.map P101.m).dot (levels n) ≤ 230999000 := by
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
  have hsmall := info _ h
  have hr := rows_hold (large hij hj hbad) (by omega)
  have hu := upper (large hij hj hbad) (by omega) h hr
  obtain ⟨F,hF,hb,hv⟩ := P101.witness hij hj (large hij hj hbad)
  have hl := numerical (M:=556) (E:=231) (C:=7848) hij hj hbad ht hd hF hb hv
    (by decide +kernel) (by decide) (by decide +kernel)
  omega

end Erdos699.Peaks.Eight.Sides2016
