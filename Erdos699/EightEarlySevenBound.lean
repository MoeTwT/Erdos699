module

public import Erdos699.EightEarlySharper
public import Erdos699.EightEarly37
public import Erdos699.EightEarlySevenPairs
public import Erdos699.EightEarlySevenPoly75

/-!
# Weighted upper bounds for the assignments to 0, 1, 2 and 7

All assignments use one multiplicity profile. The three trees split
according to whether the levels at 2 and 3 both exceed 610000.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.LastSeven
open Slots Nine Fourteen

set_option exponentiation.threshold 1000000000
set_option maxHeartbeats 10000000
set_option maxRecDepth 50000

def excluded : List Quad := [
  ⟨0,7,1,2⟩,
  ⟨0,7,2,1⟩,
  ⟨1,7,0,2⟩,
  ⟨1,7,2,0⟩,
  ⟨2,7,0,1⟩,
  ⟨2,7,1,0⟩,
  ⟨7,1,0,2⟩,
  ⟨7,2,0,1⟩]

private def weights := excluded.map (Quad.map P75.m)

private def bounded (A : Quad) (Z : ℕ) : Bool :=
  weights.all (fun w => decide (w.dot A ≤ Z))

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
  | U, .leaf => bounded (Quad.pack U) Z
  | U, .split i l r =>
    match E[i]? with
    | none => false
    | some (p,q,u,v) => check E Z (tighten U p u) l && check E Z (tighten U q v) r

private theorem verified {n Z : ℕ} {E : List Fourteen.Edge} {U : ℕ → ℕ} {t : Fourteen.Tree}
    (he : Fourteen.Holds n E)
    (hu : ∀ p, 0 < p → low 9 1000000 n p ≤ U p) (hw : check E Z U t = true) :
    ∀ w ∈ weights, w.dot (levels n) ≤ Z := by
  induction t generalizing U with
  | leaf =>
    have hx : (levels n).LE (Quad.pack U) :=
      ⟨hu 2 (by decide), hu 3 (by decide), hu 5 (by decide), hu 7 (by decide)⟩
    simp only [check, bounded, List.all_eq_true, decide_eq_true_eq] at hw
    exact fun w hmem => (Quad.dot_mono w hx).trans (hw w hmem)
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
  (.split 40 (.split 167 (.split 142 (.split 119 .leaf (.split 6 .leaf .leaf)) (.split 155
  (.split 153 (.split 18 .leaf .leaf) .leaf) .leaf)) (.split 159 (.split 37 (.split 93 .leaf
  (.split 0 .leaf .leaf)) (.split 67 (.split 95 (.split 92 .leaf .leaf) (.split 12 .leaf
  .leaf)) (.split 161 .leaf .leaf))) (.split 155 (.split 18 (.split 166 .leaf .leaf) (.split 153
  .leaf .leaf)) .leaf))) (.split 61 (.split 158 (.split 23 .leaf .leaf) (.split 8 (.split 4
  .leaf .leaf) (.split 82 .leaf .leaf))) (.split 12 (.split 14 .leaf .leaf) (.split 18 .leaf
  .leaf))))

private def right : Fourteen.Tree :=
  (.split 40 (.split 164 (.split 167 (.split 94 .leaf .leaf) (.split 93 .leaf .leaf)) (.split
  163 (.split 160 .leaf .leaf) (.split 157 (.split 97 .leaf .leaf) (.split 97 .leaf .leaf))))
  (.split 80 (.split 158 (.split 23 (.split 164 (.split 46 .leaf .leaf) .leaf) (.split 83
  .leaf (.split 164 .leaf .leaf))) (.split 91 (.split 4 .leaf (.split 107 .leaf .leaf)) (.split
  83 (.split 114 .leaf .leaf) .leaf))) (.split 164 .leaf (.split 34 (.split 58 (.split 50
  .leaf .leaf) (.split 54 .leaf (.split 156 .leaf (.split 162 .leaf (.split 160 .leaf (.split
  165 .leaf .leaf)))))) (.split 163 (.split 160 .leaf .leaf) (.split 157 (.split 30 (.split 100
  .leaf .leaf) .leaf) (.split 97 .leaf .leaf)))))))

private def upperTree : Fourteen.Tree :=
  (.split 40 (.split 164 (.split 167 (.split 155 (.split 142 (.split 94 (.split 119 .leaf
  (.split 6 .leaf .leaf)) .leaf) (.split 44 (.split 153 (.split 18 (.split 94 .leaf .leaf)
  .leaf) (.split 18 .leaf .leaf)) .leaf)) .leaf) (.split 159 (.split 12 (.split 93 (.split 95
  (.split 99 (.split 161 .leaf (.split 92 .leaf .leaf)) .leaf) (.split 99 .leaf .leaf)) (.split
  0 (.split 99 (.split 37 .leaf .leaf) .leaf) (.split 37 (.split 99 (.split 43 .leaf
  .leaf) .leaf) .leaf))) (.split 99 (.split 67 (.split 92 (.split 94 (.split 161 .leaf (.split
  42 .leaf .leaf)) (.split 120 (.split 109 .leaf .leaf) .leaf)) (.split 95 (.split 7 (.split
  42 .leaf .leaf) .leaf) (.split 42 .leaf .leaf))) (.split 94 (.split 36 (.split 161 .leaf
  .leaf) .leaf) (.split 36 .leaf .leaf))) (.split 94 .leaf .leaf))) (.split 155 (.split 69 (.split
  18 (.split 166 (.split 161 .leaf .leaf) (.split 94 (.split 161 .leaf .leaf) .leaf)) (.split
  153 .leaf .leaf)) (.split 99 .leaf .leaf)) .leaf))) (.split 197 (.split 159 .leaf .leaf) (.split
  165 .leaf (.split 97 (.split 33 .leaf (.split 163 .leaf .leaf)) (.split 157 (.split 163
  .leaf .leaf) (.split 163 .leaf .leaf)))))) (.split 37 (.split 194 (.split 158 (.split 61 (.split
  80 (.split 23 (.split 46 (.split 164 .leaf .leaf) (.split 21 (.split 85 .leaf (.split
  41 .leaf .leaf)) .leaf)) (.split 83 (.split 81 .leaf (.split 79 .leaf .leaf)) (.split 164
  (.split 88 (.split 35 .leaf .leaf) .leaf) (.split 79 (.split 38 .leaf .leaf) .leaf)))) (.split
  164 (.split 3 .leaf .leaf) (.split 190 (.split 185 .leaf .leaf) .leaf))) (.split 164 (.split
  14 (.split 99 (.split 111 .leaf .leaf) (.split 21 (.split 197 .leaf .leaf) .leaf)) (.split
  99 .leaf .leaf)) (.split 197 (.split 43 .leaf .leaf) (.split 190 .leaf (.split 185 .leaf
  .leaf))))) (.split 61 (.split 83 (.split 91 (.split 124 (.split 4 .leaf (.split 107 (.split
  8 .leaf .leaf) .leaf)) .leaf) (.split 89 (.split 114 (.split 124 .leaf .leaf) .leaf) .leaf))
  (.split 80 .leaf .leaf)) (.split 197 .leaf .leaf))) (.split 185 (.split 14 (.split 197 .leaf
  .leaf) (.split 43 .leaf .leaf)) (.split 197 .leaf (.split 34 (.split 198 (.split 196 .leaf
  (.split 188 .leaf .leaf)) (.split 186 .leaf (.split 200 (.split 192 .leaf .leaf) (.split 160
  (.split 174 .leaf (.split 178 .leaf (.split 180 .leaf .leaf))) (.split 178 .leaf (.split 180
  .leaf (.split 179 .leaf (.split 165 .leaf .leaf)))))))) (.split 97 (.split 165 .leaf (.split 33
  (.split 196 .leaf .leaf) (.split 163 .leaf (.split 100 .leaf .leaf)))) (.split 163 .leaf (.split
  157 (.split 30 .leaf .leaf) .leaf))))))) (.split 197 (.split 18 .leaf .leaf) (.split 179 (.split
  164 .leaf .leaf) (.split 97 .leaf .leaf)))))

private theorem left_ok : check base 222999000 (tighten (fun _ => 1000000) 2 610000) left = true :=
  by decide +kernel

private theorem right_ok : check base 222999000 (tighten (fun _ => 1000000) 3 610000) right = true :=
  by decide +kernel

private theorem upper_ok : check extra 222999000 (fun _ => 1000000) upperTree = true :=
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

private theorem bound {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    ∀ w ∈ weights, w.dot (levels n) ≤ 222999000 := by
  have he := base_holds hn hn14
  by_cases h2 : (levels n).a ≤ 610000
  · exact verified he (cap_one (p:=2) hn14 h2) left_ok
  by_cases h3 : (levels n).b ≤ 610000
  · exact verified he (cap_one (p:=3) hn14 h3) right_ok
  have hh := SumSharp.height_of_two_three hn hn14 (lt_of_not_ge h2) (lt_of_not_ge h3)
  exact verified (extra_holds hh hn14) (cap hn14) upper_ok

theorem upper {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) {r : Quad}
    (hr : r ∈ excluded) : (r.map P75.m).dot (levels n) ≤ 222999000 :=
  bound hn hn14 _ (List.mem_map_of_mem hr)

end Erdos699.Peaks.Eight.LastSeven
