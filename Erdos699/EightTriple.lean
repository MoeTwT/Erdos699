module

public import Erdos699.EightTripleA
public import Erdos699.EightTripleB
public import Erdos699.NineEnvelope
public import Erdos699.NinePairBoundsProof1

/-!
# Four bounds for sums of three exponents in column eight

Use the pair estimates on fourteen consecutive integers. Only 2, 3 and 7
need the extra three-prime estimates on nine consecutive integers.
All bounds apply to arbitrary positions and to coincident maxima.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight
open Slots Finset Nine Fourteen

set_option maxHeartbeats 5000000
set_option exponentiation.threshold 1000000000

private def within (a b c Z : ℕ) : (ℕ → ℕ) → Fourteen.Tree → Bool
  | U, .leaf => decide (U a + U b + U c ≤ Z)
  | U, .split i l r =>
    match Envelope.baseEdges[i]? with
    | none => false
    | some (p,q,u,v) => within a b c Z (tighten U p u) l && within a b c Z (tighten U q v) r

private theorem verified {n a b c Z : ℕ} {U : ℕ → ℕ} {t : Fourteen.Tree}
    (he : Fourteen.Holds n Envelope.baseEdges)
    (hu : ∀ p, Fourteen.level 1000000 n p ≤ U p)
    (hw : within a b c Z U t = true) :
    let L := Fourteen.level 1000000 n
    L a + L b + L c ≤ Z := by
  induction t generalizing U with
  | leaf =>
    simp only [within, decide_eq_true_eq] at hw
    exact (Nat.add_le_add (Nat.add_le_add (hu a) (hu b)) (hu c)).trans hw
  | split i l r ihl ihr =>
    have shrink {p u : ℕ} (ht : Fourteen.level 1000000 n p ≤ u)
        (q : ℕ) : Fourteen.level 1000000 n q ≤ tighten U p u q := by
      unfold tighten
      split
      · rename_i h
        subst q
        exact le_min (hu p) ht
      · exact hu q
    cases hi : Envelope.baseEdges[i]? with
    | none => simp [within, hi] at hw
    | some e =>
      rcases e with ⟨p,q,u,v⟩
      simp only [within, hi, Bool.and_eq_true] at hw
      rcases he _ (List.mem_of_getElem? hi) with h | h
      · exact ihl (shrink h) hw.1
      · exact ihr (shrink h) hw.2

private def tree235 : Fourteen.Tree :=
  .split 9
    (.split 2 (.split 5 (.split 8 .leaf .leaf) (.split 14 .leaf .leaf)) .leaf)
    (.split 24 (.split 26 (.split 8 .leaf .leaf) .leaf)
      (.split 27 (.split 28 (.split 29 .leaf .leaf) .leaf)
        (.split 30 (.split 31 .leaf .leaf) .leaf)))

private def tree257 : Fourteen.Tree :=
  .split 0 (.split 1 .leaf (.split 21 .leaf .leaf))
    (.split 26 (.split 4 (.split 23 .leaf (.split 25 .leaf .leaf)) .leaf)
      (.split 21 (.split 3 .leaf .leaf)
        (.split 24 .leaf (.split 28 .leaf (.split 30 (.split 31 .leaf .leaf) .leaf)))))

private def tree357 : Fourteen.Tree :=
  .split 2
    (.split 0 (.split 6 .leaf (.split 12 .leaf .leaf))
      (.split 3 (.split 14 .leaf .leaf) (.split 8 .leaf (.split 10 .leaf .leaf))))
    (.split 17 (.split 6 .leaf .leaf) (.split 18 .leaf .leaf))

private theorem ok235 : within 2 3 5 2322000 (fun _ => 1000000) tree235 = true := by
  decide +kernel

private theorem ok257 : within 2 5 7 2318000 (fun _ => 1000000) tree257 = true := by
  decide +kernel

private theorem ok357 : within 3 5 7 2372000 (fun _ => 1000000) tree357 = true := by
  decide +kernel

private theorem uncap {a b c x y z C : ℕ} (h : min a x + min b y + min c z < C) :
    a + b + c < C + (a-x) + (b-y) + (c-z) := by
  have add (u v : ℕ) : min u v + (u-v) = u := by omega
  have := add a x
  have := add b y
  have := add c z
  omega

private theorem arithmetic237 {a b c : ℕ}
    (ha : a ≤ 1000000) (hb : b ≤ 1000000) (hc : c ≤ 1000000)
    (h33 : a ≤ 632612 ∨ b ≤ 911987)
    (h18 : b ≤ 910080 ∨ c ≤ 907372)
    (h23 : a ≤ 646080 ∨ c ≤ 902862)
    (h8 : a ≤ 670080 ∨ b ≤ 842880)
    (h10 : a ≤ 710080 ∨ b ≤ 716066)
    (h22 : a ≤ 734080 ∨ c ≤ 696629)
    (hA : min a 602400 + min b 1000000 + min c 901950 < 2388400)
    (hB : min a 653460 + min b 903890 + min c 1000000 < 2414100)
    (h0 : min a 653061 + min b 828062 + min c 825018 < 2284243)
    (h1 : min a 624036 + min b 908483 + min c 934343 < 2371576) :
    a + b + c ≤ 2425000 := by
  rcases h33 with h | h
  · rcases h18 with k | k
    · have t := uncap hB
      clear * - t h k hc
      omega
    · have t := uncap hA
      clear * - t h k hb
      omega
  · rcases h23 with k | k
    · have t := uncap hB
      clear * - t h k hc
      omega
    · rcases h8 with l | l
      · have t := uncap h1
        clear * - t h k l
        omega
      · rcases h10 with m | m
        · have t := uncap h0
          clear * - t k l m
          omega
        · clear * - ha k m h22
          omega

private theorem nine_edge {n p q u v : ℕ} (hp : 0 < p) (hq : 0 < q)
    (h : Fourteen.holds n (p,q,u,v)) :
    low 9 1000000 n p ≤ u ∨ low 9 1000000 n q ≤ v :=
  h.imp ((Envelope.compare hp).trans ·) ((Envelope.compare hq).trans ·)

theorem triple237 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    let L := low 9 1000000 n
    L 2 + L 3 + L 7 ≤ 2425000 := by
  have hn9 : 9 ≤ n := le_trans (by decide) hn14
  have hm (p : ℕ) : low 9 1000000 n p ≤ 1000000 :=
    (Nat.sub_le _ _).trans (Nine.level_max hn9 1000000 p)
  have he := Envelope.verified hn hn14
  have h0 := Gain.cut0_holds hn hn9
  have h1 := Gain.cut1_holds hn hn9
  simp only [Gain.cut0, Gain.cut1, Combine.Row.holds, Combine.Row.value, levels,
    Quad.pack, one_mul, zero_mul, min_self, Nat.add_zero] at h0 h1
  apply arithmetic237 (hm 2) (hm 3) (hm 7) _ _ _ _ _ _ (tripleA hn hn9) (tripleB hn hn9) h0 h1
  · exact nine_edge (by decide) (by decide) (PairBounds.edge8 hn hn14)
  all_goals exact nine_edge (by decide) (by decide) (he _ (by decide +kernel))

theorem low89 {n p : ℕ} (hp : 0 < p) : low 8 1000000 n p ≤ low 9 1000000 n p := by
  apply Nat.sub_le_sub_right
  apply Nat.clog_mono_right
  apply Nat.pow_le_pow_left
  apply Nat.pow_le_pow_right hp
  exact Finset.sup_le (fun s hs =>
    le_sup (f := fun t => (n-t).factorization p) (range_mono (by decide : 8 ≤ 9) hs))

theorem triples_sharp {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    let L := Nine.low 8 1000000 n
    L 2 + L 3 + L 5 ≤ 2322000 ∧ L 2 + L 3 + L 7 ≤ 2425000 ∧
    L 2 + L 5 + L 7 ≤ 2318000 ∧ L 3 + L 5 + L 7 ≤ 2372000 := by
  have he := Envelope.verified hn hn14
  have hm := Fourteen.level_max hn14 1000000
  have h {p : ℕ} (hp : 0 < p) : low 8 1000000 n p ≤ Fourteen.level 1000000 n p :=
    (low89 hp).trans (Envelope.compare hp)
  have h2 := h (p:=2) (by decide)
  have h3 := h (p:=3) (by decide)
  have h5 := h (p:=5) (by decide)
  have h7 := h (p:=7) (by decide)
  refine ⟨(Nat.add_le_add (Nat.add_le_add h2 h3) h5).trans (verified he hm ok235),
    ?_, (Nat.add_le_add (Nat.add_le_add h2 h5) h7).trans (verified he hm ok257),
    (Nat.add_le_add (Nat.add_le_add h3 h5) h7).trans (verified he hm ok357)⟩
  exact (Nat.add_le_add (Nat.add_le_add (low89 (p:=2) (by decide)) (low89 (p:=3) (by decide)))
    (low89 (p:=7) (by decide))).trans (triple237 hn hn14)

theorem triples {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    let L := Nine.low 8 1000000 n
    L 2 + L 3 + L 5 ≤ 2450000 ∧ L 2 + L 3 + L 7 ≤ 2450000 ∧
    L 2 + L 5 + L 7 ≤ 2450000 ∧ L 3 + L 5 + L 7 ≤ 2450000 := by
  obtain ⟨a,b,c,d⟩ := triples_sharp hn hn14
  exact ⟨a.trans (by decide), b.trans (by decide), c.trans (by decide), d.trans (by decide)⟩

end Erdos699.Peaks.Eight
