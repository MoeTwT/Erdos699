module

public import Erdos699.EightFirst
public import Erdos699.EightEarlyInterleave
public import Erdos699.EightEarlySides1620UpperPairs
public import Erdos699.EightEarlySides1620Rows
public import Erdos699.EightEarlySides1620Pairs
public import Erdos699.EightEarlySides1620Poly102

/-!
# Exclusions from estimates for distinct positions
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Sides1620
open Slots Nine Fourteen Grid
open LastFive (Branch)
open Interleave (test test_le inspect sound)

set_option exponentiation.threshold 1000000000
set_option maxRecDepth 60000
set_option Elab.async false
set_option maxHeartbeats 95000000

def excluded : List Quad := [⟨1,6,2,0⟩]

private def accept (U : Quad) (o : Interleave.Order) (r : Cut) : Bool :=
  excluded.all fun v => test (v.map P102.m) U o r 258999000

private def base := Grid.edges ++ pairs

private theorem base_hold {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    Fourteen.Holds n base :=
  holds_append (Grid.edges_hold hn hn14) (pairs_verified hn hn14)

private def extra := base ++ TailPairs.edges ++ FinalPairs.edges ++ Sides1620Upper.pairs

private theorem lower_height {h H n : ℕ} (hH : h ≤ H) (hn : 2^H ≤ n) : 2^h ≤ n :=
  (Nat.pow_le_pow_right (by decide : 0 < 2) hH).trans hn

private theorem extra_holds {n : ℕ} (hn : 2^475000000 ≤ n) (hn14 : 14 ≤ n) :
    Fourteen.Holds n extra :=
  holds_append (holds_append (holds_append (base_hold
    (lower_height (by decide : 100000000 ≤ 475000000) hn)
    hn14) (TailPairs.verified hn hn14)) (FinalPairs.verified hn hn14)) (Sides1620Upper.pairs_verified hn hn14)

private def left : Branch :=
  (.pair 40 (.pair 68 (.pair 143 (.pair 119 (.tip 2) (.three 46 556909 816580 903977
  (.tip 36) (.tip 37) (.tip 11))) (.tip 45)) (.pair 67 (.pair 93 (.pair 92 (.tip
  11) (.tip 43)) (.pair 0 (.tip 3) (.tip 0))) (.three 4 524315 910569 806420 (.tip
  45) (.tip 11) (.tip 45)))) (.pair 61 (.pair 81 (.tip 0) (.pair 4 (.tip 0)
  (.tip 0))) (.pair 12 (.tip 0) (.tip 18))))

private def right : Branch :=
  (.pair 40 (.pair 21 (.pair 94 (.pair 68 (.pair 119 (.tip 20) (.tip 0)) (.pair
  93 (.tip 0) (.tip 0))) (.pair 0 (.pair 93 (.pair 166 (.pair 95 (.tip 32)
  (.tip 32)) (.tip 29)) (.tip 29)) (.tip 29))) (.pair 101 (.pair 173 (.tip 29) (.tip
  0)) (.pair 97 (.pair 191 (.tip 0) (.tip 0)) (.pair 30 (.tip 24) (.pair 191
  (.tip 0) (.tip 47)))))) (.pair 80 (.pair 35 (.pair 188 (.pair 21 (.pair 186 (.tip
  29) (.tip 29)) (.tip 29)) (.tip 29)) (.pair 91 (.pair 4 (.tip 0) (.tip 0))
  (.pair 83 (.pair 178 (.tip 0) (.tip 0)) (.tip 29)))) (.pair 21 (.pair 3 (.tip
  29) (.tip 29)) (.pair 34 (.pair 50 (.pair 180 (.tip 29) (.tip 29)) (.pair 52
  (.pair 58 (.tip 29) (.tip 29)) (.pair 169 (.pair 167 (.tip 29) (.tip 0)) (.pair
  182 (.pair 189 (.tip 0) (.tip 0)) (.pair 183 (.tip 0) (.tip 0)))))) (.pair 191
  (.pair 172 (.tip 29) (.tip 0)) (.pair 30 (.tip 0) (.pair 97 (.tip 0) (.tip
  47))))))))

private def upperTree : Branch :=
  (.pair 40 (.pair 210 (.pair 94 (.pair 68 (.pair 143 (.pair 119 (.tip 2) (.three
  46 566894 816580 893992 (.tip 36) (.pair 6 (.tip 36) (.tip 38)) (.tip 11))) (.three
  4 532495 902390 806420 (.tip 45) (.tip 11) (.tip 45))) (.pair 67 (.pair 93 (.pair
  92 (.three 46 590337 816580 870549 (.tip 43) (.tip 13) (.tip 13)) (.tip 13)) (.pair
  0 (.tip 3) (.tip 0))) (.three 4 532495 902390 806420 (.tip 45) (.three 35 576333
  844706 854251 (.tip 40) (.tip 38) (.tip 3)) (.tip 45)))) (.pair 99 (.pair 67 (.pair
  0 (.pair 93 (.three 26 623158 804372 827268 (.tip 43) (.pair 95 (.three 28 617019
  772723 851604 (.tip 13) (.pair 92 (.tip 13) (.tip 13)) (.tip 0)) (.three 28 617019
  779640 844688 (.tip 28) (.pair 239 (.tip 28) (.tip 28)) (.tip 0))) (.tip 0)) (.pair
  12 (.three 26 634377 804355 816067 (.tip 0) (.pair 185 (.three 7 640493 791159 835245
  (.tip 7) (.pair 156 (.tip 28) (.tip 0)) (.tip 7)) (.tip 26)) (.tip 8)) (.tip
  0))) (.pair 37 (.pair 243 (.tip 1) (.tip 1)) (.tip 16))) (.pair 155 (.pair 69
  (.three 39 547443 894583 819664 (.tip 45) (.tip 38) (.tip 39)) (.three 26 623158 804372
  827268 (.tip 11) (.tip 13) (.tip 0))) (.tip 16))) (.pair 21 (.pair 0 (.pair 93
  (.pair 166 (.pair 95 (.pair 156 (.tip 1) (.pair 163 (.pair 162 (.pair 92 (.pair
  190 (.tip 0) (.pair 174 (.pair 161 (.tip 0) (.tip 1)) (.tip 1))) (.pair 238
  (.pair 237 (.tip 1) (.tip 1)) (.tip 1))) (.tip 19)) (.tip 32))) (.pair 156 (.tip
  1) (.pair 163 (.pair 239 (.pair 162 (.tip 1) (.tip 19)) (.pair 240 (.tip 1)
  (.tip 1))) (.tip 32)))) (.tip 1)) (.pair 166 (.pair 156 (.tip 1) (.pair 185 (.pair
  164 (.pair 241 (.tip 1) (.pair 175 (.pair 222 (.tip 1) (.pair 163 (.tip 32)
  (.tip 32))) (.pair 222 (.tip 1) (.tip 32)))) (.tip 32)) (.pair 242 (.pair 222 (.tip
  1) (.pair 165 (.tip 32) (.tip 29))) (.tip 1)))) (.tip 1))) (.pair 243 (.pair 166
  (.pair 156 (.tip 1) (.pair 176 (.tip 1) (.tip 1))) (.tip 1)) (.tip 1))) (.tip
  1)))) (.pair 222 (.tip 1) (.pair 97 (.pair 33 (.pair 221 (.tip 15) (.pair 204
  (.tip 15) (.tip 15))) (.pair 204 (.tip 0) (.tip 0))) (.pair 204 (.tip 0) (.pair
  30 (.tip 0) (.pair 191 (.tip 0) (.tip 47))))))) (.pair 80 (.pair 37 (.pair 35
  (.pair 61 (.pair 243 (.tip 29) (.pair 188 (.pair 21 (.pair 166 (.pair 187 (.pair
  186 (.tip 29) (.tip 29)) (.tip 29)) (.tip 29)) (.tip 29)) (.pair 179 (.pair 79
  (.pair 177 (.tip 29) (.tip 0)) (.pair 41 (.pair 184 (.pair 166 (.tip 29) (.tip
  29)) (.tip 29)) (.tip 29))) (.pair 21 (.tip 29) (.tip 29))))) (.pair 99 (.pair 243
  (.tip 1) (.tip 1)) (.pair 243 (.tip 1) (.pair 21 (.pair 222 (.tip 1) (.pair
  166 (.pair 187 (.pair 186 (.tip 29) (.pair 192 (.pair 184 (.tip 29) (.tip 29))
  (.tip 29))) (.tip 29)) (.tip 29))) (.tip 1))))) (.pair 79 (.pair 91 (.pair 4 (.pair
  178 (.tip 0) (.tip 0)) (.tip 0)) (.pair 83 (.pair 178 (.pair 88 (.tip 0)
  (.tip 0)) (.pair 114 (.tip 0) (.tip 0))) (.pair 179 (.tip 0) (.tip 29)))) (.pair
  99 (.tip 1) (.tip 1)))) (.pair 99 (.tip 16) (.tip 1))) (.pair 222 (.pair 37
  (.pair 243 (.tip 1) (.pair 99 (.pair 14 (.tip 1) (.tip 1)) (.pair 61 (.pair
  188 (.tip 0) (.tip 0)) (.tip 1)))) (.tip 1)) (.pair 210 (.pair 21 (.pair 243
  (.tip 29) (.pair 166 (.pair 187 (.pair 186 (.tip 29) (.pair 192 (.pair 184 (.tip
  29) (.tip 29)) (.tip 29))) (.pair 188 (.pair 184 (.tip 29) (.tip 29)) (.tip 29)))
  (.tip 29))) (.tip 29)) (.pair 34 (.pair 201 (.pair 215 (.pair 180 (.tip 0) (.pair
  226 (.tip 0) (.tip 0))) (.pair 220 (.tip 0) (.pair 195 (.tip 0) (.tip 0))))
  (.pair 221 (.pair 195 (.tip 0) (.pair 219 (.pair 230 (.tip 0) (.tip 0)) (.pair
  197 (.pair 214 (.tip 0) (.pair 231 (.tip 0) (.tip 0))) (.pair 213 (.pair 232
  (.pair 231 (.tip 0) (.tip 0)) (.tip 0)) (.pair 157 (.pair 228 (.tip 0) (.tip
  15)) (.tip 15)))))) (.pair 223 (.pair 213 (.pair 219 (.tip 0) (.tip 0)) (.pair 217
  (.pair 189 (.pair 194 (.pair 168 (.pair 167 (.tip 0) (.tip 0)) (.pair 158 (.tip
  0) (.pair 169 (.tip 0) (.tip 0)))) (.pair 169 (.pair 167 (.tip 0) (.tip 0))
  (.pair 181 (.tip 0) (.pair 171 (.pair 170 (.tip 0) (.tip 15)) (.tip 15))))) (.pair
  172 (.pair 194 (.tip 15) (.pair 170 (.tip 0) (.tip 15))) (.pair 203 (.tip 15)
  (.pair 233 (.tip 15) (.pair 173 (.tip 15) (.pair 234 (.tip 15) (.tip 15))))))) (.pair
  233 (.tip 15) (.pair 203 (.tip 15) (.pair 234 (.tip 15) (.tip 15)))))) (.pair 217
  (.pair 172 (.tip 15) (.tip 15)) (.pair 225 (.pair 203 (.tip 15) (.pair 182 (.pair
  235 (.pair 200 (.tip 15) (.pair 159 (.tip 15) (.tip 0))) (.pair 199 (.pair 160
  (.tip 15) (.pair 236 (.tip 0) (.tip 0))) (.pair 160 (.tip 15) (.pair 236 (.tip
  0) (.tip 0))))) (.pair 199 (.tip 15) (.tip 15)))) (.pair 204 (.pair 183 (.pair 203
  (.tip 15) (.pair 199 (.tip 15) (.pair 229 (.tip 15) (.pair 182 (.tip 0) (.pair
  205 (.tip 0) (.tip 0)))))) (.pair 205 (.tip 15) (.pair 199 (.tip 0) (.tip 0))))
  (.pair 183 (.tip 15) (.tip 15)))))))) (.pair 97 (.pair 204 (.pair 221 (.tip 15) (.tip
  15)) (.pair 33 (.pair 221 (.tip 15) (.tip 15)) (.pair 191 (.tip 0) (.tip 0))))
  (.pair 204 (.tip 0) (.pair 30 (.tip 0) (.pair 191 (.tip 0) (.tip 47))))))))))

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
    (v.map P102.m).sum ≤ 627 := by decide +kernel

private theorem upper {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) {v : Quad}
    (hv : v ∈ excluded)
    (hr : ∀ i, Interleave.Condition (rows i).1 (rows i).2 (levels n)) :
    (v.map P102.m).dot (levels n) ≤ 258999000 := by
  have finish : ∀ {A o r}, (levels n).LE A →
      Interleave.Condition o r (levels n) → accept A o r = true →
      (v.map P102.m).dot (levels n) ≤ 258999000 := by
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
  obtain ⟨F,hF,hb,hv⟩ := P102.witness hij hj (large hij hj hbad)
  have hl := numerical (M:=627) (E:=259) (C:=8112) hij hj hbad ht hd hF hb hv
    (by decide +kernel) (by decide) (by decide +kernel)
  omega

end Erdos699.Peaks.Eight.Sides1620
