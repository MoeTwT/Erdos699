module

public import Erdos699.EightLateBound
public import Erdos699.EightEarlyWeighted
public import Erdos699.EightFifthPairs

/-!
# Upper bound for the nested weights 75, 75, 43 and 33

The maximum pair excludes the primes 3 and 7 together. We refine the
simple sum on each leaf using both orientations of the weighted bound.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Fifth
open Nine Fourteen Late

set_option exponentiation.threshold 1000000000
set_option maxHeartbeats 8000000
set_option maxRecDepth 50000

def weight (x : Quad) := 33*x.sum + 10*triple x + 32*pair x

private def ceiling (A : Quad) :=
  33*min (10*A.sum) (25330000 + min (A.a+5*A.c) (5*A.a+A.c)) + 100*triple A + 320*pair A

private theorem weight_le {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n)
    {A : Quad} (hx : (levels n).LE A) : 10 * weight (levels n) ≤ ceiling A := by
  obtain ⟨hw,hw'⟩ := weighted_37 hn hn14
  obtain ⟨ha,hb,hc,hd⟩ := hx
  have hp : pair (levels n) ≤ pair A := by
    unfold pair
    exact max_le_max (max_le_max (Nat.add_le_add ha hb) (Nat.add_le_add ha hc))
      (max_le_max (Nat.add_le_add ha hd)
        (max_le_max (Nat.add_le_add hb hc) (Nat.add_le_add hc hd)))
  have ht : triple (levels n) ≤ triple A := by
    unfold triple
    exact max_le_max (max_le_max (Nat.add_le_add (Nat.add_le_add ha hb) hc)
      (Nat.add_le_add (Nat.add_le_add ha hb) hd))
      (max_le_max (Nat.add_le_add (Nat.add_le_add ha hc) hd)
        (Nat.add_le_add (Nat.add_le_add hb hc) hd))
  clear hn
  simp only [weight, ceiling, Quad.sum]
  omega

private def base : List Fourteen.Edge :=
  Envelope.baseEdges ++ PairBounds.edges ++ PeakPairs.edges ++ MoreEdges.edges ++ TwoThree.edges ++ Pair37.edges ++ pairs

private def extra := base ++ TailPairs.edges ++ FinalPairs.edges

private theorem base_holds {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    Fourteen.Holds n base :=
  holds_append (holds_append (holds_append (holds_append (holds_append (holds_append
    (Envelope.verified hn hn14) (PairBounds.verified hn hn14)) (PeakPairs.verified hn hn14))
    (MoreEdges.verified hn hn14)) (TwoThree.verified hn hn14))
    (Pair37.verified hn hn14)) (pairs_verified hn hn14)

private theorem lower_height {h H n : ℕ} (hH : h ≤ H) (hn : 2^H ≤ n) : 2^h ≤ n :=
  (Nat.pow_le_pow_right (by decide : 0 < 2) hH).trans hn

private theorem extra_holds {n : ℕ} (hn : 2^475000000 ≤ n) (hn14 : 14 ≤ n) :
    Fourteen.Holds n extra :=
  holds_append (holds_append (base_holds
    (lower_height (by decide : 100000000 ≤ 475000000) hn)
    hn14) (TailPairs.verified hn hn14)) (FinalPairs.verified hn hn14)

private def check (E : List Fourteen.Edge) (Z : ℕ) : (ℕ → ℕ) → Fourteen.Tree → Bool
  | U, .leaf => decide (ceiling (Quad.pack U) ≤ Z)
  | U, .split i l r =>
    match E[i]? with
    | none => false
    | some (p,q,u,v) => check E Z (tighten U p u) l && check E Z (tighten U q v) r

private theorem verified {n Z : ℕ} {E : List Fourteen.Edge} {U : ℕ → ℕ} {t : Fourteen.Tree}
    (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) (he : Fourteen.Holds n E)
    (hu : ∀ p, 0 < p → low 9 1000000 n p ≤ U p) (hw : check E Z U t = true) :
    10 * weight (levels n) ≤ Z := by
  induction t generalizing U with
  | leaf =>
    have hx : (levels n).LE (Quad.pack U) :=
      ⟨hu 2 (by decide), hu 3 (by decide), hu 5 (by decide), hu 7 (by decide)⟩
    simp only [check, decide_eq_true_eq] at hw
    exact (weight_le hn hn14 hx).trans hw
  | split i l r ihl ihr =>
    have shrink {p u : ℕ} (h : Fourteen.level 1000000 n p ≤ u)
        (q : ℕ) (hq : 0 < q) : low 9 1000000 n q ≤ tighten U p u q := by
      unfold tighten
      split
      · rename_i heq
        subst q
        exact le_min (hu p hq) ((Envelope.compare hq).trans h)
      · exact hu q hq
    cases hi : E[i]? with
    | none => simp [check, hi] at hw
    | some e =>
      rcases e with ⟨p,q,u,v⟩
      simp only [check, hi, Bool.and_eq_true] at hw
      rcases he _ (List.mem_of_getElem? hi) with h | h
      · exact ihl (shrink h) hw.1
      · exact ihr (shrink h) hw.2

private def left : Fourteen.Tree :=
  (.split 40 (.split 67 (.split 68 (.split 119 .leaf .leaf) .leaf) (.split 155 (.split 119
  (.split 143 .leaf .leaf) (.split 142 .leaf (.split 18 .leaf .leaf))) (.split 18 .leaf .leaf)))
  (.split 43 (.split 61 (.split 35 .leaf (.split 8 (.split 4 .leaf .leaf) .leaf)) .leaf)
  (.split 67 .leaf (.split 18 .leaf .leaf))))

private def right : Fourteen.Tree :=
  (.split 80 (.split 40 (.split 94 (.split 68 .leaf .leaf) (.split 21 .leaf .leaf)) (.split
  91 (.split 81 .leaf (.split 4 .leaf (.split 107 .leaf .leaf))) (.split 35 .leaf (.split
  83 (.split 114 .leaf .leaf) .leaf)))) (.split 21 (.split 40 (.split 94 (.split 68 .leaf
  .leaf) .leaf) .leaf) (.split 34 (.split 52 .leaf .leaf) (.split 103 (.split 101 .leaf .leaf)
  (.split 97 .leaf (.split 30 .leaf .leaf))))))

private def upperTree : Fourteen.Tree :=
  (.split 80 (.split 40 (.split 99 (.split 94 (.split 67 (.split 68 (.split 119 (.split
  159 .leaf .leaf) (.split 6 .leaf .leaf)) (.split 95 .leaf .leaf)) (.split 155 (.split 119
  (.split 143 (.split 159 .leaf .leaf) .leaf) (.split 18 (.split 6 .leaf (.split 68 .leaf
  .leaf)) (.split 142 .leaf .leaf))) (.split 18 .leaf .leaf))) (.split 36 (.split 93 (.split 95
  .leaf .leaf) (.split 12 .leaf .leaf)) (.split 39 (.split 129 (.split 18 .leaf (.split 155
  .leaf .leaf)) (.split 155 .leaf .leaf)) (.split 69 .leaf .leaf)))) (.split 94 (.split 6 .leaf
  (.split 95 .leaf .leaf)) (.split 21 (.split 0 (.split 93 (.split 189 (.split 95 (.split
  157 .leaf .leaf) .leaf) (.split 95 (.split 158 (.split 92 (.split 156 .leaf .leaf) .leaf)
  .leaf) (.split 158 (.split 63 .leaf .leaf) .leaf))) (.split 189 .leaf .leaf)) .leaf) .leaf))) (.split
  111 (.split 91 (.split 88 (.split 81 .leaf (.split 8 (.split 4 .leaf (.split 107
  .leaf .leaf)) .leaf)) (.split 61 .leaf .leaf)) (.split 83 (.split 60 (.split 23 .leaf (.split
  89 (.split 81 .leaf (.split 114 (.split 124 .leaf .leaf) .leaf)) (.split 79 (.split 35
  .leaf .leaf) .leaf))) .leaf) (.split 79 (.split 23 .leaf .leaf) (.split 41 (.split 46 .leaf
  .leaf) .leaf)))) (.split 99 (.split 12 (.split 43 .leaf .leaf) (.split 39 (.split 18 .leaf
  (.split 129 .leaf .leaf)) (.split 69 .leaf .leaf))) .leaf))) (.split 99 (.split 40 (.split 94
  (.split 67 (.split 68 (.split 119 (.split 159 .leaf .leaf) (.split 6 .leaf .leaf)) (.split
  95 .leaf .leaf)) (.split 155 (.split 119 (.split 143 (.split 159 .leaf .leaf) .leaf) (.split
  18 (.split 6 .leaf (.split 68 .leaf .leaf)) (.split 142 .leaf .leaf))) (.split 18 .leaf
  .leaf))) (.split 36 (.split 93 (.split 95 .leaf .leaf) (.split 12 .leaf .leaf)) (.split 39
  (.split 129 (.split 18 .leaf (.split 155 .leaf .leaf)) (.split 155 .leaf .leaf)) (.split 69
  .leaf .leaf)))) (.split 37 (.split 14 .leaf .leaf) (.split 39 (.split 18 .leaf (.split 129
  .leaf .leaf)) (.split 67 .leaf .leaf)))) (.split 21 (.split 40 (.split 94 (.split 6 .leaf
  (.split 95 .leaf .leaf)) (.split 0 (.split 93 (.split 189 (.split 95 (.split 157 .leaf
  .leaf) .leaf) (.split 95 (.split 158 (.split 92 (.split 156 .leaf .leaf) .leaf) .leaf) (.split
  158 (.split 63 .leaf .leaf) .leaf))) (.split 189 .leaf .leaf)) .leaf)) .leaf) (.split 34 (.split
  189 .leaf (.split 187 (.split 177 .leaf .leaf) (.split 180 (.split 177 .leaf .leaf) (.split
  188 .leaf (.split 177 .leaf (.split 192 .leaf .leaf)))))) (.split 189 .leaf (.split 97 (.split
  33 (.split 161 .leaf (.split 177 .leaf .leaf)) (.split 177 .leaf (.split 171 .leaf .leaf)))
  (.split 171 .leaf (.split 30 .leaf .leaf))))))))

private theorem left_ok : check base 1689990000 (tighten (fun _ => 1000000) 2 610000) left = true :=
  by decide +kernel

private theorem right_ok : check base 1689990000 (tighten (fun _ => 1000000) 3 610000) right = true :=
  by decide +kernel

private theorem upper_ok : check extra 1689990000 (fun _ => 1000000) upperTree = true :=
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

theorem bound {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    10 * weight (levels n) ≤ 1689990000 := by
  have he := base_holds hn hn14
  by_cases h2 : (levels n).a ≤ 610000
  · exact verified hn hn14 he (cap_one (p:=2) hn14 h2) left_ok
  by_cases h3 : (levels n).b ≤ 610000
  · exact verified hn hn14 he (cap_one (p:=3) hn14 h3) right_ok
  have hh := SumSharp.height_of_two_three hn hn14 (lt_of_not_ge h2) (lt_of_not_ge h3)
  exact verified hn hn14 (extra_holds hh hn14) (cap hn14) upper_ok

end Erdos699.Peaks.Eight.Fifth
