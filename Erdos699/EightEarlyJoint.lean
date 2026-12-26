module

public import Erdos699.EightEarly37
public import Erdos699.EightEarlySharper
public import Erdos699.NineGainScale

/-!
# The sum of the four exponents with two extra weights

The pair 3 and 7 can have a larger sum than the other pairs. Here we
bound its weighted contribution together with the remaining two terms.
If a truncated component must decrease, moving it below its cap costs
at least the full excess of its individual upper bound over that cap.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight
open Slots Nine Fourteen

set_option exponentiation.threshold 1000000000
set_option maxHeartbeats 6000000
set_option maxRecDepth 50000

namespace JointBound

private def value (A : Quad) := 3*A.sum + 2*(A.b+A.d)

private def gain (A : Quad) (r : Combine.Row) : ℕ :=
  let e := r.excess A
  if e = 0 then 0 else
    min (3*(e+(A.a-r.cap.a))) (5*(e+min (A.b-r.cap.b) (A.d-r.cap.d)))

private theorem gap {x X : ℕ} (h : x ≤ X) (u : ℕ) :
    let v := min X u - min x u
    v ≤ X-x ∧ (0 < v → v+(X-u) ≤ X-x) := by
  dsimp
  omega

private theorem pay {a b d u v w A B D e : ℕ}
    (ha : a ≤ A ∧ (0 < a → a+u ≤ A)) (hb : b ≤ B ∧ (0 < b → b+v ≤ B))
    (hd : d ≤ D ∧ (0 < d → d+w ≤ D)) (he : e ≤ a+b+d) :
    (if e = 0 then 0 else min (3*(e+u)) (5*(e+min v w))) ≤ 3*A + 5*B + 5*D := by
  split
  · exact Nat.zero_le _
  by_cases h : 0 < a
  · exact (min_le_left ..).trans (by omega)
  · exact (min_le_right ..).trans (by omega)

private theorem charged {x A : Quad} {r : Combine.Row} (hx : x.LE A)
    (hr : r.holds x) (hw : r.w = ⟨1,1,0,1⟩) : value x + gain A r ≤ value A := by
  obtain ⟨ha,hb,hc,hd⟩ := hx
  have he : r.excess A ≤ (min A.a r.cap.a - min x.a r.cap.a) +
      (min A.b r.cap.b - min x.b r.cap.b) + (min A.d r.cap.d - min x.d r.cap.d) := by
    simp only [Combine.Row.excess, Combine.Row.holds, Combine.Row.value, hw, one_mul, zero_mul,
      Nat.zero_min, Nat.add_zero] at hr ⊢
    omega
  have h : gain A r ≤ 3*(A.a-x.a) + 5*(A.b-x.b) + 5*(A.d-x.d) :=
    pay (gap ha r.cap.a) (gap hb r.cap.b) (gap hd r.cap.d) he
  clear he hr hw
  unfold value Quad.sum
  omega

private def acceptable (A : Quad) : Bool :=
  decide (value A ≤ 12272902 + gain A Gain.cut1 ∨
    value A ≤ 12272902 + gain A Gain.cut2 ∨
    value A ≤ 12272902 + gain A Gain.cut4 ∨
    value A ≤ 12272902 + gain A Gain.cut105)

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
    (hw : inspect U t = true) : value (levels n) ≤ 12272902 := by
  induction t generalizing U with
  | leaf =>
    have hn9 := (show 9 ≤ 14 by decide).trans hn14
    have hx : (levels n).LE (Quad.pack U) :=
      ⟨(Envelope.compare (by decide)).trans (hu 2), (Envelope.compare (by decide)).trans (hu 3),
       (Envelope.compare (by decide)).trans (hu 5), (Envelope.compare (by decide)).trans (hu 7)⟩
    simp only [inspect, acceptable, decide_eq_true_eq] at hw
    rcases hw with h|h|h|h
    · exact Nat.le_of_add_le_add_right ((charged hx (Gain.cut1_holds hn hn9) rfl).trans h)
    · exact Nat.le_of_add_le_add_right ((charged hx (Gain.cut2_holds hn hn9) rfl).trans h)
    · exact Nat.le_of_add_le_add_right ((charged hx (Gain.cut4_holds hn hn9) rfl).trans h)
    · exact Nat.le_of_add_le_add_right ((charged hx (Gain.cut105_holds hn hn9) rfl).trans h)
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
  (.split 18
    (.split 35
      (.split 21
        (.split 40
          (.split 119
            (.split 141
              (.split 94 .leaf .leaf) .leaf)
            (.split 12
              (.split 68 .leaf
                (.split 9
                  (.split 0 .leaf
                    (.split 99 .leaf .leaf)) .leaf))
              (.split 9
                (.split 6
                  (.split 143 .leaf .leaf)
                  (.split 99
                    (.split 67
                      (.split 68 .leaf .leaf)
                      (.split 142
                        (.split 68 .leaf .leaf)
                        (.split 44
                          (.split 39
                            (.split 36 .leaf
                              (.split 146 .leaf
                                (.split 94 .leaf .leaf)))
                            (.split 36 .leaf .leaf)) .leaf))) .leaf)) .leaf)))
          (.split 37
            (.split 61 .leaf .leaf)
            (.split 99 .leaf .leaf)))
        (.split 9
          (.split 37 .leaf .leaf)
          (.split 34 .leaf .leaf)))
      (.split 9
        (.split 60 .leaf
          (.split 37 .leaf .leaf))
        (.split 80 .leaf .leaf)))
    (.split 21
      (.split 155
        (.split 139
          (.split 119
            (.split 94 .leaf .leaf)
            (.split 99 .leaf .leaf))
          (.split 69
            (.split 153 .leaf .leaf) .leaf)) .leaf)
      (.split 9 .leaf .leaf)))

private theorem verified : inspect (fun _ => 1000000) tree = true := by decide +kernel

private theorem edge9 {n p q u v : ℕ} (hp : 0 < p) (hq : 0 < q)
    (h : Fourteen.holds n (p,q,u,v)) :
    low 9 1000000 n p ≤ u ∨ low 9 1000000 n q ≤ v :=
  h.imp ((Envelope.compare hp).trans ·) ((Envelope.compare hq).trans ·)

private theorem others {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    let x := levels n
    x.a+x.b ≤ 1743000 ∧ x.a+x.c ≤ 1743000 ∧ x.a+x.d ≤ 1743000 ∧
    x.b+x.c ≤ 1743000 ∧ x.c+x.d ≤ 1743000 := by
  have he := Envelope.verified hn hn14
  have hm := levels_max ((show 9 ≤ 14 by decide).trans hn14)
  simp only [Quad.LE, levels, Quad.pack] at hm
  simp only [levels, Quad.pack]
  clear hn hn14
  refine ⟨?_,?_,?_,?_,?_⟩
  · have h : low 9 1000000 n 2 ≤ 710080 ∨ low 9 1000000 n 3 ≤ 716066 :=
      edge9 (by decide) (by decide) (he _ (by decide +kernel))
    omega
  · have h : low 9 1000000 n 2 ≤ 670080 ∨ low 9 1000000 n 5 ≤ 900076 :=
      edge9 (by decide) (by decide) (he _ (by decide +kernel))
    have k : low 9 1000000 n 2 ≤ 830080 ∨ low 9 1000000 n 5 ≤ 707265 :=
      edge9 (by decide) (by decide) (he _ (by decide +kernel))
    omega
  · have h : low 9 1000000 n 2 ≤ 734080 ∨ low 9 1000000 n 7 ≤ 696629 :=
      edge9 (by decide) (by decide) (he _ (by decide +kernel))
    omega
  · have h : low 9 1000000 n 3 ≤ 734080 ∨ low 9 1000000 n 5 ≤ 735858 :=
      edge9 (by decide) (by decide) (he _ (by decide +kernel))
    omega
  · have h : low 9 1000000 n 5 ≤ 718080 ∨ low 9 1000000 n 7 ≤ 742313 :=
      edge9 (by decide) (by decide) (he _ (by decide +kernel))
    omega

end JointBound

theorem joint_caps {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    let x := levels n
    3*x.sum + 2*(x.a+x.b) ≤ 12272902 ∧ 3*x.sum + 2*(x.a+x.c) ≤ 12272902 ∧
    3*x.sum + 2*(x.a+x.d) ≤ 12272902 ∧ 3*x.sum + 2*(x.b+x.c) ≤ 12272902 ∧
    3*x.sum + 2*(x.b+x.d) ≤ 12272902 ∧ 3*x.sum + 2*(x.c+x.d) ≤ 12272902 := by
  have hs := sum_sharp hn hn14
  obtain ⟨h1,h2,h3,h4,h5⟩ := JointBound.others hn hn14
  have h := JointBound.sound hn hn14 (JointBound.edges_hold hn hn14)
    (Fourteen.level_max hn14 1000000) JointBound.verified
  clear hn hn14
  refine ⟨?_,?_,?_,?_,h,?_⟩ <;> omega

theorem pair_joint {n p q : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n)
    (hp : p ∈ indices 8) (hq : q ∈ indices 8) (hne : p ≠ q) :
    3*(levels n).sum + 2*(low 9 1000000 n p + low 9 1000000 n q) ≤ 12272902 := by
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := joint_caps hn hn14
  clear hn hn14
  simp only [levels, Quad.pack] at h1 h2 h3 h4 h5 h6 ⊢
  have cases' (i : ℕ) (hi : i ∈ indices 8) : i = 2 ∨ i = 3 ∨ i = 5 ∨ i = 7 := by
    rwa [show indices 8 = {2,3,5,7} by decide +kernel, Finset.mem_insert, Finset.mem_insert,
      Finset.mem_insert, Finset.mem_singleton] at hi
  rcases cases' p hp with rfl|rfl|rfl|rfl <;>
    rcases cases' q hq with rfl|rfl|rfl|rfl <;> omega

end Erdos699.Peaks.Eight
