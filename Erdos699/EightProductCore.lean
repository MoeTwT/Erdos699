module

public import Erdos699.EightProductTree
public import Erdos699.EightProductBound
public import Erdos699.EightTwinEstimate
public import Erdos699.EightEarly37
public import Erdos699.EightTwins
import all Erdos699.EightTwins

/-!
# Height and divisibility inputs for the shared-position certificates
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.ProductBound
open Slots Nine Fourteen Finset

set_option exponentiation.threshold 1000000000
set_option maxHeartbeats 5000000

structure Facts (n p q : ℕ) : Prop where
  large : 2^100000000 ≤ n
  hn14 : 14 ≤ n
  together : Together n p q
  collision : low 9 1000000 n p + low 9 1000000 n q < 1000000

theorem facts {n j p q : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ r : ℕ, r.Prime ∧ 8 ≤ r ∧ r ∣ Nat.gcd (n.choose 8) (n.choose j))
    {pos : ℕ → ℕ} (ht : ∀ r, pos r < 8) (hd : ∀ r, top n 8 r ∣ n-pos r)
    (hp : p ∈ indices 8) (hq : q ∈ indices 8) (hne : p ≠ q) (he : pos p = pos q) :
    Facts n p q := by
  refine ⟨large hij hj hbad, by omega, ⟨pos p, (ht p).trans (by decide), ?_, ?_⟩,
    Twins.same hij hj hbad ht hd hp hq hne he⟩
  · exact ninth_dvd hij hj hbad hp (ht p) (hd p)
  · rw [he]
    exact ninth_dvd hij hj hbad hq (ht q) (hd q)

def edges : List Fourteen.Edge :=
  Envelope.baseEdges ++ PairBounds.edges ++ PeakPairs.edges ++ MoreEdges.edges ++
    TwoThree.edges ++ Pair37.edges

private theorem edge_valid {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    Fourteen.Holds n edges :=
  holds_append (holds_append (holds_append (holds_append (holds_append
    (Envelope.verified hn hn14) (PairBounds.verified hn hn14)) (PeakPairs.verified hn hn14))
    (MoreEdges.verified hn hn14)) (TwoThree.verified hn hn14)) (Pair37.verified hn hn14)

theorem pair_cap {n p q u v : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n)
    (hp : 0 < p) (hq : 0 < q) (hm : (p,q,u,v) ∈ edges) :
    min (low 9 1000000 n p) (u+1) + min (low 9 1000000 n q) (v+1) < u+v+2 := by
  have h : low 9 1000000 n p ≤ u ∨ low 9 1000000 n q ≤ v :=
    (edge_valid hn hn14 _ hm).imp ((Envelope.compare hp).trans ·) ((Envelope.compare hq).trans ·)
  clear hn hm
  omega

end Erdos699.Peaks.Eight.ProductBound
