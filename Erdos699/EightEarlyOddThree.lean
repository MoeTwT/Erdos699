module

public import Erdos699.EightEarlyInterleave
public import Erdos699.EightEarlyOddThreeRows
public import Erdos699.EightEarlyOddThreePairs
public import Erdos699.EightEarlyOddThreePoly69

/-!
# Exclusions from an arithmetic progression of three positions
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.OddThree
open Slots Nine Fourteen Grid
open LastFive (Branch)
open Interleave (test test_le inspect sound)

set_option exponentiation.threshold 1000000000
set_option maxRecDepth 60000
set_option Elab.async false
set_option maxHeartbeats 95000000

def excluded : List Quad := [⟨2,1,0,6⟩]

private def accept (U : Quad) (o : Interleave.Order) (r : Cut) : Bool :=
  excluded.all fun v => test (v.map P69.m) U o r 185999000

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
  (.pair 61 (.pair 40 (.tip 20) (.pair 8 (.pair 4 (.pair 35 (.tip 0) (.tip
  0)) (.pair 157 (.tip 0) (.tip 0))) (.pair 82 (.pair 35 (.tip 49) (.tip 49))
  (.tip 49)))) (.pair 12 (.pair 40 (.pair 68 (.tip 37) (.tip 37)) (.pair 43 (.tip
  49) (.tip 0))) (.pair 18 (.tip 2) (.tip 2))))

private def right : Branch :=
  (.pair 80 (.pair 40 (.tip 29) (.pair 91 (.pair 81 (.tip 0) (.pair 4 (.pair
  160 (.tip 0) (.pair 8 (.tip 0) (.tip 0))) (.pair 107 (.pair 157 (.tip 0)
  (.tip 0)) (.pair 8 (.pair 158 (.tip 0) (.tip 0)) (.tip 0))))) (.pair 35 (.tip
  29) (.pair 83 (.pair 114 (.pair 160 (.tip 0) (.pair 158 (.tip 0) (.tip 0)))
  (.pair 26 (.pair 160 (.tip 0) (.tip 0)) (.tip 0))) (.tip 29))))) (.pair 21 (.pair
  40 (.tip 29) (.tip 29)) (.pair 34 (.pair 58 (.tip 29) (.tip 29)) (.pair 97
  (.tip 29) (.tip 29)))))

private def upperTree : Branch :=
  (.pair 61 (.pair 80 (.pair 40 (.tip 29) (.pair 8 (.pair 91 (.pair 81 (.tip
  0) (.pair 4 (.pair 160 (.tip 0) (.tip 0)) (.pair 107 (.pair 157 (.tip 0)
  (.tip 0)) (.pair 158 (.tip 0) (.tip 0))))) (.pair 35 (.tip 29) (.pair 26 (.pair
  160 (.tip 0) (.pair 114 (.pair 90 (.tip 0) (.tip 0)) (.tip 0))) (.tip 29))))
  (.pair 82 (.pair 35 (.pair 23 (.three 48 618883 675820 582119 (.tip 29) (.tip 49)
  (.tip 49)) (.three 48 618883 675820 582119 (.tip 29) (.tip 49) (.tip 49))) (.pair 83
  (.pair 124 (.pair 114 (.pair 160 (.tip 48) (.pair 159 (.pair 91 (.tip 0) (.tip
  0)) (.three 48 618883 675820 582119 (.pair 156 (.tip 0) (.tip 0)) (.tip 48) (.tip
  48)))) (.pair 160 (.tip 48) (.pair 26 (.three 48 618883 675820 582119 (.tip 0) (.tip
  48) (.tip 48)) (.tip 48)))) (.pair 26 (.pair 89 (.pair 160 (.three 48 618883 675820
  582119 (.tip 0) (.tip 49) (.tip 49)) (.pair 114 (.three 48 618883 675820 582119 (.pair
  159 (.tip 0) (.pair 156 (.tip 0) (.tip 0))) (.tip 49) (.tip 49)) (.three 48
  618883 675820 582119 (.tip 0) (.tip 49) (.tip 49)))) (.three 48 618883 675820 582119 (.tip
  0) (.tip 49) (.tip 49))) (.three 48 618883 675820 582119 (.tip 0) (.tip 49) (.tip
  49)))) (.three 48 618883 675820 582119 (.tip 29) (.tip 49) (.tip 49)))) (.pair 79 (.pair
  23 (.three 48 618883 675820 582119 (.tip 29) (.tip 49) (.tip 49)) (.three 48 618883
  675820 582119 (.pair 83 (.tip 0) (.tip 29)) (.tip 49) (.tip 49))) (.three 48 618883
  675820 582119 (.tip 29) (.tip 49) (.tip 49)))))) (.pair 21 (.pair 40 (.tip 29) (.three
  48 619485 675218 582119 (.tip 29) (.tip 49) (.tip 49))) (.pair 34 (.pair 169 (.three
  48 619485 675218 582119 (.tip 29) (.tip 49) (.tip 49)) (.pair 189 (.pair 178 (.tip
  49) (.three 50 662689 659606 571427 (.tip 49) (.tip 50) (.tip 50))) (.pair 178 (.tip
  49) (.pair 191 (.pair 181 (.three 49 650256 673455 583332 (.tip 49) (.tip 49) (.tip
  49)) (.three 49 655895 667816 583332 (.tip 49) (.tip 50) (.tip 49))) (.pair 193 (.three
  50 659697 662598 571427 (.tip 49) (.tip 50) (.tip 50)) (.pair 173 (.three 50 664173
  658122 571427 (.tip 49) (.tip 15) (.tip 50)) (.pair 172 (.pair 185 (.tip 49) (.three
  50 659573 662723 571427 (.tip 49) (.tip 50) (.tip 50))) (.three 50 659573 662723 571427
  (.tip 49) (.tip 50) (.tip 50))))))))) (.pair 33 (.pair 171 (.tip 29) (.pair 178 (.tip
  29) (.pair 173 (.tip 15) (.tip 0)))) (.pair 97 (.tip 29) (.tip 29)))))) (.pair 190
  (.pair 12 (.pair 93 (.pair 6 (.tip 38) (.tip 38)) (.pair 43 (.pair 40 (.tip
  1) (.pair 99 (.pair 14 (.three 50 664173 658122 571427 (.tip 49) (.tip 1) (.tip
  50)) (.tip 50)) (.three 50 664173 658122 571427 (.tip 49) (.tip 1) (.tip 50)))) (.pair
  99 (.pair 37 (.tip 0) (.tip 0)) (.tip 1)))) (.pair 18 (.pair 99 (.pair 6
  (.tip 2) (.pair 36 (.tip 38) (.tip 38))) (.tip 1)) (.pair 69 (.tip 2) (.tip
  2)))) (.pair 21 (.pair 40 (.tip 29) (.three 49 654306 669405 583332 (.tip 49) (.tip
  49) (.tip 49))) (.pair 97 (.pair 34 (.pair 187 (.pair 178 (.tip 49) (.three 49
  654306 669405 583332 (.tip 49) (.tip 49) (.tip 49))) (.pair 189 (.pair 178 (.tip 49)
  (.three 50 664173 658122 571427 (.tip 49) (.pair 163 (.tip 0) (.tip 15)) (.tip 50)))
  (.pair 178 (.tip 49) (.pair 193 (.pair 181 (.tip 49) (.pair 191 (.three 49 655895
  667816 583332 (.tip 49) (.tip 50) (.tip 49)) (.three 50 659697 662598 571427 (.tip 49)
  (.tip 50) (.tip 50)))) (.pair 173 (.three 50 664173 658122 571427 (.tip 49) (.tip 15)
  (.tip 50)) (.pair 172 (.pair 185 (.tip 49) (.three 50 659573 662723 571427 (.tip 49)
  (.tip 50) (.tip 50))) (.three 50 659573 662723 571427 (.tip 49) (.tip 50) (.tip 50))))))))
  (.pair 171 (.tip 29) (.pair 33 (.pair 178 (.tip 29) (.pair 173 (.tip 15) (.tip
  0))) (.tip 29)))) (.pair 34 (.tip 29) (.tip 29))))))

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
    (v.map P69.m).sum ≤ 457 := by decide +kernel

private theorem upper {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) {v : Quad}
    (hv : v ∈ excluded)
    (hr : ∀ i, Interleave.Condition (rows i).1 (rows i).2 (levels n)) :
    (v.map P69.m).dot (levels n) ≤ 185999000 := by
  have finish : ∀ {A o r}, (levels n).LE A →
      Interleave.Condition o r (levels n) → accept A o r = true →
      (v.map P69.m).dot (levels n) ≤ 185999000 := by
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
  obtain ⟨F,hF,hb,hv⟩ := P69.witness hij hj
  have hl := numerical (M:=457) (E:=186) (C:=4967) hij hj hbad ht hd hF hb hv
    (by decide +kernel) (by decide) (by decide +kernel)
  omega

end Erdos699.Peaks.Eight.OddThree
