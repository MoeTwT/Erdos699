module

public import Erdos699.EightSum
public import Erdos699.NineGain3021
public import Erdos699.NinePowerBands
public import Erdos699.NineTailPairs
public import Erdos699.NineFinalPairs
import all Erdos699.FourteenSound

/-!
# A uniform bound for four large prime powers

The modular inverse checks for 2 and 3 require only lower bounds on
their exponents. Up to the higher cutoff at least one of them must be
small. Beyond the cutoff additional pair constraints apply.

Each leaf of the three finite trees combines individual caps with the
excess of one of three previously certified bounds on 2, 3 and 7.
All bounds in this file are independent of the column paired with 8.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight
open Nine NineLarge Fourteen

set_option exponentiation.threshold 1000000000
set_option maxHeartbeats 5000000
set_option maxRecDepth 50000

namespace SumSharp

private theorem lift_pair {n t a b : ℕ} (hn : 14 ≤ n)
    (h2 : 610000 < (levels n).a) (h3 : 610000 < (levels n).b)
    (ha : 2^a ≤ n) (ht : t*1000000 < a*610001)
    (hc : FourteenCRT.pair t b 3 2 (exponent 3 t) t = true) :
    2^b ≤ n := by
  by_contra! hb
  have h {p : ℕ} (hp : 0 < p) (hl : 610001 ≤ low 9 1000000 n p) :
      2^t < NineCRT.peak n p := by
    have htop : 2^t < Slots.top n 9 p := by
      apply (Nat.pow_lt_pow_iff_left (by decide : 1000000 ≠ 0)).mp
      calc
        _ = 2^(t*1000000) := (pow_mul _ _ _).symm
        _ < 2^(a * low 9 1000000 n p) :=
          Nat.pow_lt_pow_right (by decide) (ht.trans_le (Nat.mul_le_mul_left _ hl))
        _ ≤ n ^ low 9 1000000 n p := by rw [pow_mul]; exact Nat.pow_le_pow_left ha _
        _ ≤ _ := low_pow _ _ _ hp
    apply htop.trans_le
    apply Nat.pow_le_pow_right hp
    exact Finset.sup_le fun r hr =>
      Finset.le_sup (f := fun u => (n-u).factorization p)
        (Finset.range_mono (by decide : 9 ≤ 14) hr)
  rcases FourteenCRT.pair_sound hn hb hc with h3'|h2'
  · exact (h (by decide : 0 < 3) h3).not_ge h3'
  · exact (h (by decide : 0 < 2) h2).not_ge h2'

theorem height_of_two_three {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n)
    (h2 : 610000 < (levels n).a) (h3 : 610000 < (levels n).b) :
    2^475000000 ≤ n := by
  have h121 := lift_pair hn14 h2 h3 hn (by decide) pair_100_121
  have h147 := lift_pair hn14 h2 h3 h121 (by decide) pair_121_147
  have h179 := lift_pair hn14 h2 h3 h147 (by decide) pair_147_179
  have h218 := lift_pair hn14 h2 h3 h179 (by decide) pair_179_218
  have h265 := lift_pair hn14 h2 h3 h218 (by decide) pair_218_265
  have h323 := lift_pair hn14 h2 h3 h265 (by decide) pair_265_323
  have h393 := lift_pair hn14 h2 h3 h323 (by decide) pair_323_393
  exact lift_pair hn14 h2 h3 h393 (by decide) pair_393_475

private def base : List Fourteen.Edge :=
  Envelope.baseEdges ++ PairBounds.edges ++ PeakPairs.edges ++ MoreEdges.edges ++ TwoThree.edges

private def extra := base ++ TailPairs.edges ++ FinalPairs.edges

private theorem base_holds {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    Fourteen.Holds n base :=
  holds_append (holds_append (holds_append (holds_append
    (Envelope.verified hn hn14) (PairBounds.verified hn hn14)) (PeakPairs.verified hn hn14))
    (MoreEdges.verified hn hn14)) (TwoThree.verified hn hn14)

private theorem lower_height {h H n : ℕ} (hH : h ≤ H) (hn : 2^H ≤ n) : 2^h ≤ n :=
  (Nat.pow_le_pow_right (by decide : 0 < 2) hH).trans hn

private theorem extra_holds {n : ℕ} (hn : 2^475000000 ≤ n) (hn14 : 14 ≤ n) :
    Fourteen.Holds n extra :=
  holds_append (holds_append (base_holds
    (lower_height (by decide : 100000000 ≤ 475000000) hn)
    hn14) (TailPairs.verified hn hn14)) (FinalPairs.verified hn hn14)

private def good (Z : ℕ) (A : Quad) : Bool :=
  decide (A.sum ≤ Z ∨ A.sum ≤ Z + Gain.cut1.excess A ∨
    A.sum ≤ Z + Gain.cut2.excess A ∨ A.sum ≤ Z + Gain.cut105.excess A)

private theorem step {Z : ℕ} {x A : Quad} {r : Combine.Row} (hx : x.LE A)
    (hr : r.holds x) (hw : r.w = ⟨1,1,0,1⟩) (h : A.sum ≤ Z + r.excess A) : x.sum ≤ Z := by
  have he := r.excess_le A hr
  rw [hw] at he
  simp only [Quad.dot, Combine.diff, one_mul, zero_mul, Nat.add_zero] at he
  unfold Quad.LE at hx
  unfold Quad.sum at h ⊢
  omega

private theorem good_sound {x A : Quad} {Z : ℕ} (hx : x.LE A)
    (h1 : Gain.cut1.holds x) (h2 : Gain.cut2.holds x) (h3 : Gain.cut105.holds x)
    (hw : good Z A = true) : x.sum ≤ Z := by
  simp only [good, decide_eq_true_eq] at hw
  rcases hw with h|h|h|h
  · exact (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hx.1 hx.2.1)
      hx.2.2.1) hx.2.2.2).trans h
  · exact step hx h1 rfl h
  · exact step hx h2 rfl h
  · exact step hx h3 rfl h

private def check (E : List Fourteen.Edge) (Z : ℕ) : (ℕ → ℕ) → Fourteen.Tree → Bool
  | U, .leaf => good Z (Quad.pack U)
  | U, .split i l r =>
    match E[i]? with
    | none => false
    | some (p,q,u,v) => check E Z (tighten U p u) l && check E Z (tighten U q v) r

private theorem verified {n Z : ℕ} {E : List Fourteen.Edge} {U : ℕ → ℕ} {t : Fourteen.Tree}
    (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) (he : Fourteen.Holds n E)
    (hu : ∀ p, 0 < p → low 9 1000000 n p ≤ U p) (hw : check E Z U t = true) :
    (levels n).sum ≤ Z := by
  induction t generalizing U with
  | leaf =>
    have hn9 := (show 9 ≤ 14 by decide).trans hn14
    have hx : (levels n).LE (Quad.pack U) :=
      ⟨hu 2 (by decide), hu 3 (by decide), hu 5 (by decide), hu 7 (by decide)⟩
    exact good_sound hx (Gain.cut1_holds hn hn9) (Gain.cut2_holds hn hn9)
      (Gain.cut105_holds hn hn9) hw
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
  (.split 40
    (.split 18
      (.split 6 .leaf
        (.split 37
          (.split 93
            (.split 68 .leaf .leaf)
            (.split 0 .leaf .leaf))
          (.split 36
            (.split 92
              (.split 68 .leaf .leaf)
              (.split 12 .leaf .leaf))
            (.split 17 .leaf .leaf))))
      (.split 17 .leaf
        (.split 129 .leaf .leaf)))
    (.split 61
      (.split 81 .leaf
        (.split 8 .leaf .leaf))
      (.split 12
        (.split 43 .leaf .leaf)
        (.split 18 .leaf .leaf))))

private def right : Fourteen.Tree :=
  (.split 40
    (.split 21
      (.split 68 .leaf .leaf)
      (.split 97 .leaf .leaf))
    (.split 80
      (.split 81
        (.split 23 .leaf .leaf)
        (.split 91
          (.split 4 .leaf .leaf)
          (.split 83 .leaf .leaf)))
      (.split 21 .leaf
        (.split 34
          (.split 52 .leaf .leaf)
          (.split 97 .leaf .leaf)))))

private def upper : Fourteen.Tree :=
  (.split 37
    (.split 40
      (.split 149
        (.split 68
          (.split 94 .leaf .leaf)
          (.split 161
            (.split 0
              (.split 99 .leaf
                (.split 95 .leaf .leaf))
              (.split 99
                (.split 48
                  (.split 75 .leaf .leaf)
                  (.split 84 .leaf .leaf)) .leaf))
            (.split 93
              (.split 21 .leaf .leaf)
              (.split 21 .leaf .leaf))))
        (.split 160
          (.split 161 .leaf .leaf)
          (.split 97 .leaf .leaf)))
      (.split 80
        (.split 79
          (.split 81
            (.split 23
              (.split 46 .leaf .leaf)
              (.split 35 .leaf .leaf))
            (.split 91
              (.split 8 .leaf .leaf)
              (.split 26
                (.split 89 .leaf .leaf)
                (.split 83 .leaf .leaf))))
          (.split 99
            (.split 111
              (.split 61 .leaf .leaf)
              (.split 14 .leaf .leaf))
            (.split 61
              (.split 46
                (.split 21
                  (.split 3 .leaf .leaf) .leaf)
                (.split 21
                  (.split 85 .leaf
                    (.split 41 .leaf .leaf)) .leaf))
              (.split 161
                (.split 3 .leaf .leaf)
                (.split 21 .leaf .leaf)))))
        (.split 161
          (.split 14
            (.split 60 .leaf
              (.split 99
                (.split 111 .leaf .leaf)
                (.split 3 .leaf .leaf)))
            (.split 99 .leaf .leaf))
          (.split 149
            (.split 21
              (.split 3 .leaf
                (.split 41 .leaf .leaf)) .leaf)
            (.split 34
              (.split 140
                (.split 154 .leaf .leaf)
                (.split 133
                  (.split 136 .leaf .leaf)
                  (.split 162 .leaf .leaf)))
              (.split 33
                (.split 160 .leaf .leaf)
                (.split 97 .leaf .leaf)))))))
    (.split 161
      (.split 18
        (.split 6
          (.split 94 .leaf .leaf)
          (.split 99
            (.split 67
              (.split 68 .leaf
                (.split 12 .leaf .leaf))
              (.split 44
                (.split 36 .leaf .leaf)
                (.split 94 .leaf .leaf)))
            (.split 94 .leaf .leaf)))
        (.split 39
          (.split 17 .leaf .leaf)
          (.split 94 .leaf .leaf)))
      (.split 21
        (.split 94 .leaf .leaf)
        (.split 97 .leaf .leaf))))

private theorem left_ok : check base 2896435 (tighten (fun _ => 1000000) 2 610000) left = true :=
  by decide +kernel

private theorem right_ok : check base 2896435 (tighten (fun _ => 1000000) 3 610000) right = true :=
  by decide +kernel

private theorem upper_ok : check extra 2928084 (fun _ => 1000000) upper = true :=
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

end SumSharp

open SumSharp

/-- Before the second cutoff one of the first two exponents is at most 0.61. -/
theorem sum_mid {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) (hb : n < 2^475000000) :
    (Nine.levels n).sum ≤ 2896435 := by
  have he := base_holds hn hn14
  by_cases h2 : (levels n).a ≤ 610000
  · exact verified hn hn14 he (cap_one (p:=2) hn14 h2) left_ok
  have h3 : (levels n).b ≤ 610000 := le_of_not_gt fun h =>
    hb.not_ge (height_of_two_three hn hn14 (lt_of_not_ge h2) h)
  exact verified hn hn14 he (cap_one (p:=3) hn14 h3) right_ok

theorem sum_high {n : ℕ} (hn : 2^475000000 ≤ n) (hn14 : 14 ≤ n) :
    (Nine.levels n).sum ≤ 2928084 :=
  verified (lower_height (by decide : 100000000 ≤ 475000000) hn) hn14 (extra_holds hn hn14) (cap hn14) upper_ok

theorem sum_sharp {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    (Nine.levels n).sum ≤ 2928084 := by
  rcases lt_or_ge n (2^475000000) with h|h
  · exact (sum_mid hn hn14 h).trans (by decide)
  · exact sum_high h hn14

theorem sum_2930438 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    (Nine.levels n).sum ≤ 2930438 :=
  (sum_sharp hn hn14).trans (by decide)

theorem sum_sharp_eight {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    (Quad.pack (low 8 1000000 n)).sum ≤ 2928084 :=
  (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (low89 (p:=2) (by decide))
    (low89 (p:=3) (by decide))) (low89 (p:=5) (by decide))) (low89 (p:=7) (by decide))).trans
      (sum_sharp hn hn14)

end Erdos699.Peaks.Eight
