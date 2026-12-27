module

public import Erdos699.EightEarlySixCaps
public import Erdos699.EightEarly37
public import Erdos699.EightSixLeftPairs
public import Erdos699.EightSixLeftPoly92

/-!
# Weighted upper bounds for the assignments to 0, 1, 2 and 6

All assignments use one multiplicity profile. The three trees split
according to whether the levels at 2 and 3 both exceed 610000.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.SixLeft
open Slots Nine Fourteen

set_option exponentiation.threshold 1000000000
set_option maxHeartbeats 14000000
set_option maxRecDepth 50000

def excluded : List Quad := [
  ⟨2,6,1,0⟩]

private def weights := excluded.map (Quad.map P92.m)

private def factor (w : Quad) : ℕ :=
  min (min (20*w.a) (17*w.b)) (min (34*w.c) (17*w.d))

private def flipped (w : Quad) : ℕ :=
  min (min (34*w.a) (17*w.b)) (min (20*w.c) (17*w.d))

private def bounded (A : Quad) (Z : ℕ) : Bool :=
  weights.all (fun w => decide (w.dot A ≤ Z ∨
    1020 * w.dot A + factor w * 149994000 ≤
      1020 * Z + factor w * (51*A.a+60*A.b+30*A.c+60*A.d) ∨
    1020 * w.dot A + flipped w * 149994000 ≤
      1020 * Z + flipped w * (30*A.a+60*A.b+51*A.c+60*A.d)))

private theorem weight_list : weights = [
  ⟨77,32,93,116⟩] := by decide +kernel

private theorem close {n Z : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n)
    {A : Quad} (hx : (levels n).LE A) (hw : bounded A Z = true) :
    ∀ w ∈ weights, w.dot (levels n) ≤ Z := by
  have ⟨ha,hb,hc,hd⟩ := hx
  obtain ⟨h1,h2⟩ := Grid.LastSix.both hn hn14
  intro w hmem
  have h := of_decide_eq_true (List.all_eq_true.mp hw w hmem)
  rw [weight_list] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  clear hn
  rcases hmem with rfl
  simp only [Quad.dot, factor, flipped] at h ⊢
  norm_num at h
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
  | U, .leaf => bounded (Quad.pack U) Z
  | U, .split i l r =>
    match E[i]? with
    | none => false
    | some (p,q,u,v) => check E Z (tighten U p u) l && check E Z (tighten U q v) r

private theorem verified {n Z : ℕ} {E : List Fourteen.Edge} {U : ℕ → ℕ} {t : Fourteen.Tree}
    (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) (he : Fourteen.Holds n E)
    (hu : ∀ p, 0 < p → low 9 1000000 n p ≤ U p) (hw : check E Z U t = true) :
    ∀ w ∈ weights, w.dot (levels n) ≤ Z := by
  induction t generalizing U with
  | leaf =>
    have hx : (levels n).LE (Quad.pack U) :=
      ⟨hu 2 (by decide), hu 3 (by decide), hu 5 (by decide), hu 7 (by decide)⟩
    exact close hn hn14 hx hw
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
  (.split 40 (.split 174 .leaf (.split 93 .leaf .leaf)) (.split 12 (.split 195 (.split 182 (.split
  211 .leaf .leaf) (.split 199 (.split 209 .leaf .leaf) .leaf)) .leaf) .leaf))

private def right : Fourteen.Tree :=
  (.split 40 (.split 21 (.split 174 (.split 164 .leaf .leaf) (.split 93 (.split 94 .leaf .leaf)
  (.split 176 .leaf .leaf))) (.split 171 .leaf (.split 186 .leaf .leaf))) (.split 80 (.split 210
  (.split 211 (.split 166 (.split 206 .leaf .leaf) .leaf) (.split 181 (.split 180 .leaf (.split 184
  (.split 81 .leaf .leaf) .leaf)) .leaf)) (.split 91 (.split 187 .leaf .leaf) .leaf)) (.split 170
  (.split 205 .leaf (.split 168 .leaf .leaf)) (.split 34 (.split 52 .leaf (.split 189 .leaf .leaf))
  (.split 186 .leaf .leaf)))))

private def upperTree : Fourteen.Tree :=
  (.split 40 (.split 230 (.split 174 (.split 164 (.split 137 (.split 173 .leaf .leaf) .leaf) .leaf)
  (.split 201 (.split 166 (.split 93 (.split 94 .leaf (.split 165 (.split 95 (.split 159 .leaf
  .leaf) (.split 159 .leaf (.split 175 .leaf .leaf))) .leaf)) (.split 176 (.split 159 .leaf (.split
  208 .leaf .leaf)) .leaf)) .leaf) .leaf)) (.split 156 .leaf (.split 161 .leaf (.split 186 .leaf
  .leaf)))) (.split 12 (.split 80 (.split 195 (.split 182 (.split 211 (.split 166 (.split 206
  (.split 159 .leaf (.split 177 .leaf .leaf)) (.split 159 .leaf (.split 203 .leaf (.split 190 .leaf
  .leaf)))) (.split 159 .leaf .leaf)) (.split 196 (.split 179 (.split 168 (.split 178 .leaf .leaf)
  .leaf) (.split 184 (.split 192 (.split 81 .leaf (.split 163 (.split 181 .leaf .leaf) .leaf))
  .leaf) .leaf)) (.split 159 .leaf (.split 169 .leaf .leaf)))) (.split 91 (.split 199 (.split 209
  .leaf .leaf) .leaf) (.split 192 (.split 162 (.split 210 .leaf .leaf) .leaf) .leaf))) .leaf)
  (.split 158 (.split 195 (.split 206 .leaf .leaf) .leaf) (.split 230 (.split 166 (.split 206
  (.split 159 .leaf (.split 177 .leaf .leaf)) (.split 159 .leaf (.split 203 .leaf (.split 212 .leaf
  .leaf)))) (.split 159 .leaf (.split 169 .leaf .leaf))) (.split 34 (.split 221 (.split 159 .leaf
  (.split 183 .leaf (.split 235 .leaf .leaf))) (.split 241 (.split 159 .leaf .leaf) (.split 188
  (.split 233 .leaf .leaf) .leaf))) (.split 97 (.split 160 .leaf .leaf) (.split 186 .leaf
  .leaf)))))) (.split 156 .leaf (.split 161 .leaf (.split 230 .leaf .leaf)))))

private theorem left_ok : check base 230999000 (tighten (fun _ => 1000000) 2 610000) left = true :=
  by decide +kernel

private theorem right_ok : check base 230999000 (tighten (fun _ => 1000000) 3 610000) right = true :=
  by decide +kernel

private theorem upper_ok : check extra 230999000 (fun _ => 1000000) upperTree = true :=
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
    ∀ w ∈ weights, w.dot (levels n) ≤ 230999000 := by
  have he := base_holds hn hn14
  by_cases h2 : (levels n).a ≤ 610000
  · exact verified hn hn14 he (cap_one (p:=2) hn14 h2) left_ok
  by_cases h3 : (levels n).b ≤ 610000
  · exact verified hn hn14 he (cap_one (p:=3) hn14 h3) right_ok
  have hh := SumSharp.height_of_two_three hn hn14 (lt_of_not_ge h2) (lt_of_not_ge h3)
  exact verified hn hn14 (extra_holds hh hn14) (cap hn14) upper_ok

theorem upper {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) {r : Quad}
    (hr : r ∈ excluded) : (r.map P92.m).dot (levels n) ≤ 230999000 :=
  bound hn hn14 _ (List.mem_map_of_mem hr)

end Erdos699.Peaks.Eight.SixLeft
