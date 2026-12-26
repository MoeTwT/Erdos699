module

public import Erdos699.EightEarlyGrid
public import Erdos699.NineGainScale
import all Erdos699.EightTriple

/-!
# Input inequalities for the two-dimensional interval proof
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Grid
open Slots Nine Fourteen

set_option exponentiation.threshold 1000000000
set_option maxHeartbeats 3000000

theorem initial {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    Limits (levels n) := by
  have hm := Fourteen.level_max hn14 1000000
  refine ⟨?_, Pair37.pair_le hn hn14, triple237 hn hn14, ?_, sum_sharp hn hn14⟩
  · have h := levels_max ((show 9 ≤ 14 by decide).trans hn14)
    simp only [Quad.LE] at h ⊢
    clear hn
    omega
  · have h := Eight.verified (Envelope.verified hn hn14) hm Eight.ok357
    have h3 := Envelope.compare (n:=n) (by decide : 0 < 3)
    have h5 := Envelope.compare (n:=n) (by decide : 0 < 5)
    have h7 := Envelope.compare (n:=n) (by decide : 0 < 7)
    simp only [levels, Quad.pack]
    clear hn
    omega

theorem pair {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n)
    (r : Erdos699.Seven.JointPade.Pair) (hr : r.numeric 1000000 100000000)
    (hc : r.seed.common) :
    min (low 9 1000000 n r.left.p) r.left.cap +
      min (low 9 1000000 n r.right.p) r.right.cap < r.seed.C := by
  let j : Nine.Joint := ⟨r.seed,.one r.left,.one r.right⟩
  choose pos ht hd using fun p => locate (by decide : 1 ≤ 9) n p
  exact j.soundAt hn (by decide) hn9 ht hd
    (show j.numeric 1000000 100000000 from ⟨rfl,hr⟩) hc (Or.inl rfl)

theorem triple {n L : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n)
    (u : Three.Data) (ha : u.a.p = 3) (hb : u.b.p = 2) (hc : u.c.p = 7)
    (hC : 1000000 + u.b.cap ≤ u.C) (hr : u.gained L 1000000 100000000)
    (hcom : u.commonGain L) :
    (Cut.mk u.b.cap u.a.cap u.c.cap u.C).holds (levels n).a (levels n).b (levels n).d := by
  have h := Gain.row_holds u ha hb hc hC hr hcom hn hn9
  simpa only [Cut.holds, Gain.row, Combine.Row.holds, Combine.Row.value, one_mul, zero_mul,
    min_self, Nat.add_zero] using h

def edges : List Fourteen.Edge :=
  Envelope.baseEdges ++ PairBounds.edges ++ PeakPairs.edges ++ MoreEdges.edges ++
  TwoThree.edges ++ Pair37.edges

theorem edges_hold {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    Fourteen.Holds n edges :=
  holds_append (holds_append (holds_append (holds_append (holds_append
    (Envelope.verified hn hn14) (PairBounds.verified hn hn14)) (PeakPairs.verified hn hn14))
    (MoreEdges.verified hn hn14)) (TwoThree.verified hn hn14)) (Pair37.verified hn hn14)

theorem edge {n p q u v : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n)
    (hp : 0 < p) (hq : 0 < q) (he : (p,q,u,v) ∈ edges) :
    low 9 1000000 n p ≤ u ∨ low 9 1000000 n q ≤ v :=
  (edges_hold hn hn14 _ he).imp ((Envelope.compare hp).trans ·) ((Envelope.compare hq).trans ·)

end Erdos699.Peaks.Eight.Grid
