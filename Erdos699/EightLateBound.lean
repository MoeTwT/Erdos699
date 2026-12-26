module

public import Erdos699.EightEarlyJoint

/-!
# A joint bound for three nested groups of primes

The pair in the last term may be any pair other than {3,7}.
The triple in the middle term may be chosen independently.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Late
open Nine Fourteen

set_option maxHeartbeats 6000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 1000000000

def pair (x : Quad) := max (max (x.a + x.b) (x.a + x.c))
  (max (x.a + x.d) (max (x.b + x.c) (x.c + x.d)))

def triple (x : Quad) := max (max (x.a+x.b+x.c) (x.a+x.b+x.d))
  (max (x.a+x.c+x.d) (x.b+x.c+x.d))

def charge (x : Quad) := 22*x.sum + 11*triple x + 20*pair x

private def limit (A : Quad) :=
  min (A.a+A.b+A.d) (min
    (2371575 + (A.a-624036) + (A.b-908483) + (A.d-934343))
    (2328586 + (A.a-604477) + (A.b-880009) + (A.d-905057)))

private def ceiling (A : Quad) :=
  22*(A.c+limit A) + 11*max (max (A.a+A.b+A.c) (limit A))
    (max (A.a+A.c+A.d) (A.b+A.c+A.d)) + 20*pair A

private theorem clipped {x A : Quad} (hx : x.LE A)
    (h1 : Gain.cut1.holds x) (h2 : Gain.cut2.holds x) :
    x.a+x.b+x.d ≤ limit A := by
  have he (x y t : ℕ) (h : x ≤ y) : x ≤ min x t + (y-t) := by omega
  obtain ⟨ha,hb,_,hd⟩ := hx
  simp only [Gain.cut1, Gain.cut2, Combine.Row.holds, Combine.Row.value, one_mul, zero_mul,
    min_self, Nat.add_zero] at h1 h2
  refine le_min (by omega) (le_min ?_ ?_)
  · have := he _ _ 624036 ha
    have := he _ _ 908483 hb
    have := he _ _ 934343 hd
    omega
  · have := he _ _ 604477 ha
    have := he _ _ 880009 hb
    have := he _ _ 905057 hd
    omega

private theorem charge_le {x A : Quad} (hx : x.LE A)
    (h1 : Gain.cut1.holds x) (h2 : Gain.cut2.holds x) : charge x ≤ ceiling A := by
  have hl := clipped hx h1 h2
  obtain ⟨ha,hb,hc,hd⟩ := hx
  have hp : pair x ≤ pair A := by
    unfold pair
    exact max_le_max (max_le_max (Nat.add_le_add ha hb) (Nat.add_le_add ha hc))
      (max_le_max (Nat.add_le_add ha hd)
        (max_le_max (Nat.add_le_add hb hc) (Nat.add_le_add hc hd)))
  exact Nat.add_le_add (Nat.add_le_add
    (Nat.mul_le_mul_left 22 (show x.sum ≤ A.c+limit A by unfold Quad.sum; omega))
    (Nat.mul_le_mul_left 11 (max_le_max (max_le_max (Nat.add_le_add (Nat.add_le_add ha hb) hc) hl)
      (max_le_max (Nat.add_le_add (Nat.add_le_add ha hc) hd)
        (Nat.add_le_add (Nat.add_le_add hb hc) hd))))) (Nat.mul_le_mul_left 20 hp)

private def acceptable (A : Quad) : Bool := decide (ceiling A ≤ 121999000)

private def edges : List Fourteen.Edge :=
  Envelope.baseEdges ++ PairBounds.edges ++ PeakPairs.edges ++ MoreEdges.edges ++
  TwoThree.edges ++ Pair37.edges

private theorem edges_hold {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    Fourteen.Holds n edges :=
  holds_append (holds_append (holds_append (holds_append (holds_append
    (Envelope.verified hn hn14) (PairBounds.verified hn hn14)) (PeakPairs.verified hn hn14))
    (MoreEdges.verified hn hn14)) (TwoThree.verified hn hn14)) (Pair37.verified hn hn14)

private def inspect : (ℕ → ℕ) → Fourteen.Tree → Bool
  | U, .leaf => acceptable (Quad.pack U)
  | U, .split i l r =>
    match edges[i]? with
    | none => false
    | some (p,q,u,v) => inspect (tighten U p u) l && inspect (tighten U q v) r

private theorem sound {n : ℕ} {U : ℕ → ℕ} {t : Fourteen.Tree}
    (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) (he : Fourteen.Holds n edges)
    (hu : ∀ p, Fourteen.level 1000000 n p ≤ U p)
    (hw : inspect U t = true) : charge (levels n) ≤ 121999000 := by
  induction t generalizing U with
  | leaf =>
    have hn9 := (show 9 ≤ 14 by decide).trans hn14
    have hx : (levels n).LE (Quad.pack U) :=
      ⟨(Envelope.compare (by decide)).trans (hu 2), (Envelope.compare (by decide)).trans (hu 3),
       (Envelope.compare (by decide)).trans (hu 5), (Envelope.compare (by decide)).trans (hu 7)⟩
    simp only [inspect, acceptable, decide_eq_true_eq] at hw
    exact (charge_le hx (Gain.cut1_holds hn hn9) (Gain.cut2_holds hn hn9)).trans hw
  | split i l r ihl ihr =>
    have shrink {p u : ℕ} (h : Fourteen.level 1000000 n p ≤ u)
        (q : ℕ) : Fourteen.level 1000000 n q ≤ tighten U p u q := by
      unfold tighten
      split
      · rename_i hq
        subst q
        exact le_min (hu p) h
      · exact hu q
    cases hi : edges[i]? with
    | none => simp [inspect, hi] at hw
    | some e =>
      rcases e with ⟨p,q,u,v⟩
      simp only [inspect, hi, Bool.and_eq_true] at hw
      rcases he _ (List.mem_of_getElem? hi) with h | h
      · exact ihl (shrink h) hw.1
      · exact ihr (shrink h) hw.2

private def tree : Fourteen.Tree :=
  (.split 40 (.split 21 (.split 99 (.split 67 (.split 68 (.split 94 (.split 119 .leaf .leaf) .leaf)
    (.split 93 (.split 94 .leaf (.split 95 (.split 122 (.split 92 .leaf .leaf) (.split 92 .leaf
    .leaf)) (.split 12 .leaf (.split 109 .leaf .leaf)))) (.split 37 .leaf (.split 12 .leaf .leaf))))
    (.split 155 (.split 94 (.split 119 (.split 143 .leaf .leaf) (.split 142 (.split 6 .leaf .leaf)
    (.split 18 .leaf .leaf))) (.split 69 (.split 18 (.split 39 .leaf .leaf) (.split 39 .leaf .leaf))
    (.split 109 .leaf .leaf))) (.split 39 (.split 18 .leaf .leaf) .leaf))) (.split 94 (.split 68
    .leaf .leaf) (.split 93 (.split 9 .leaf .leaf) (.split 0 .leaf .leaf)))) (.split 9 (.split 36
    .leaf (.split 69 .leaf .leaf)) (.split 33 (.split 49 .leaf .leaf) (.split 97 .leaf (.split 101
    .leaf .leaf))))) (.split 9 (.split 61 (.split 81 .leaf (.split 8 (.split 91 (.split 4 .leaf
    .leaf) .leaf) (.split 82 .leaf .leaf))) (.split 12 (.split 43 .leaf .leaf) (.split 44 (.split 18
    .leaf .leaf) .leaf))) (.split 80 (.split 35 (.split 46 .leaf .leaf) (.split 91 (.split 8 (.split
    4 .leaf .leaf) .leaf) (.split 82 (.split 83 .leaf .leaf) .leaf))) (.split 21 .leaf (.split 34
    (.split 58 .leaf (.split 49 .leaf (.split 54 .leaf (.split 73 .leaf .leaf)))) (.split 33 (.split
    49 .leaf .leaf) (.split 97 .leaf (.split 101 .leaf .leaf))))))))

private theorem checked : inspect (fun _ => 1000000) tree = true := by decide +kernel

theorem upper {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    charge (levels n) ≤ 121999000 :=
  sound hn hn14 (edges_hold hn hn14) (Fourteen.level_max hn14 1000000) checked

end Erdos699.Peaks.Eight.Late
