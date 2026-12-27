module

public import Erdos699.EightCommonOverlap2061

/-!
# An overlap estimate for arbitrary rows of order 2061

The degree-80 inequality bounds the sum of levels at 2 and 5.
If this sum were below 756000, four boxes would cover all possibilities.
Combining the resulting estimate with the complementary bounds gives
an overlap estimate independent of the midpoint partition.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.CommonPeaks
open Slots Nine

set_option Elab.async false
set_option exponentiation.threshold 1000000000
set_option maxRecDepth 60000
set_option maxHeartbeats 6000000

namespace SixOverlap

private def weakAC0Tree : ProductTree.Branch :=
  (.cut 58 ⟨0,874678,0,900884⟩
    (.tip 1 [])
    (.cut 57 ⟨0,0,312255,974789⟩
      (.tip 1 [])
      (.tip 1 [])
      (.tip 1 [(38,57),(30,58)])
      (.cut 57 ⟨0,0,312255,974788⟩
        (.tip 1 [])
        (.tip 1 [])
        (.tip 1 [(68,58)])
        (.tip 1 [(68,58)])))
    (.tip 1 [])
    (.cut 59 ⟨0,923542,0,824426⟩
      (.tip 1 [])
      (.tip 1 [(68,59)])
      (.tip 1 [])
      (.tip 1 [(68,53)])))

private theorem weakAC0Checked :
    ProductTree.inspect combined ⟨68,68,38,68⟩ 167999710 ⟨416247,999999,367526,999999⟩ weakAC0Tree = true := by
  decide +kernel

private def weakAC1Tree : ProductTree.Branch :=
  (.cut 58 ⟨0,874678,0,900884⟩
    (.tip 1 [])
    (.cut 57 ⟨0,0,309893,977151⟩
      (.tip 1 [])
      (.tip 1 [])
      (.tip 1 [(68,5)])
      (.cut 57 ⟨0,0,312255,974789⟩
        (.tip 1 [])
        (.tip 1 [])
        (.tip 1 [(38,57),(30,58)])
        (.cut 57 ⟨0,0,312255,974788⟩
          (.tip 1 [])
          (.tip 1 [])
          (.tip 1 [(68,58)])
          (.tip 1 [(68,58)]))))
    (.tip 1 [])
    (.cut 59 ⟨0,923542,0,824426⟩
      (.tip 1 [])
      (.tip 1 [(68,59)])
      (.tip 1 [])
      (.tip 1 [(68,53)])))

private theorem weakAC1Checked :
    ProductTree.inspect combined ⟨68,68,38,68⟩ 167999710 ⟨431769,999999,339751,999999⟩ weakAC1Tree = true := by
  decide +kernel

private def weakAC2Tree : ProductTree.Branch :=
  (.cut 20 ⟨0,890214,0,835254⟩
    (.tip 1 [])
    (.cut 58 ⟨0,874169,0,901392⟩
      (.tip 1 [])
      (.cut 57 ⟨0,0,309893,977151⟩
        (.tip 1 [])
        (.tip 1 [])
        (.tip 1 [(68,5)])
        (.cut 57 ⟨0,0,312255,974789⟩
          (.tip 1 [])
          (.tip 1 [])
          (.tip 1 [(38,57),(30,58)])
          (.cut 57 ⟨0,0,312255,974788⟩
            (.tip 1 [])
            (.tip 1 [])
            (.tip 1 [(68,58)])
            (.tip 1 [(68,58)]))))
      (.tip 1 [])
      (.tip 1 [(68,58)]))
    (.tip 1 [])
    (.tip 1 [(68,53)]))

private theorem weakAC2Checked :
    ProductTree.inspect combined ⟨68,68,38,68⟩ 167999710 ⟨440443,999999,324229,999999⟩ weakAC2Tree = true := by
  decide +kernel

private def weakAC3Tree : ProductTree.Branch :=
  (.cut 20 ⟨0,890214,0,835254⟩
    (.tip 1 [])
    (.cut 58 ⟨0,874169,0,901392⟩
      (.tip 1 [])
      (.cut 57 ⟨0,0,309893,977151⟩
        (.tip 1 [])
        (.tip 1 [])
        (.tip 1 [(68,5)])
        (.tip 1 [(68,5)]))
      (.tip 1 [])
      (.tip 1 [(68,47)]))
    (.tip 1 [])
    (.tip 1 [(68,53)]))

private theorem weakAC3Checked :
    ProductTree.inspect combined ⟨68,68,38,68⟩ 167999710 ⟨484154,999999,315555,999999⟩ weakAC3Tree = true := by
  decide +kernel

private theorem weakAC {x : Quad} (hv : ProductTree.Valid combined x) (h : shared x) :
    756000 ≤ x.a + x.c := by
  have hk := h.1
  have hm := h.2.1
  have hl := h.2.2.1
  simp only [Quad.LE] at hk hm
  clear h
  apply le_of_not_gt
  intro h
  by_cases ha : x.a ≤ 416247
  · refine (not_lt_of_ge hl) (ProductTree.sound hv ?_ weakAC0Checked)
    simp only [Quad.LE]
    omega
  by_cases hb : x.a ≤ 431769
  · refine (not_lt_of_ge hl) (ProductTree.sound hv ?_ weakAC1Checked)
    simp only [Quad.LE]
    omega
  by_cases hc : x.a ≤ 440443
  · refine (not_lt_of_ge hl) (ProductTree.sound hv ?_ weakAC2Checked)
    simp only [Quad.LE]
    omega
  refine (not_lt_of_ge hl) (ProductTree.sound hv ?_ weakAC3Checked)
  simp only [Quad.LE]
  omega

private def uniform (x : Quad) : Prop :=
  shared x ∧ 756000 ≤ x.a + x.c ∧ 1510000 ≤ x.b + x.d

private theorem uniform_of_order {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨2,0,6,1⟩) : uniform (levels n) := by
  obtain ⟨hl, hu⟩ := profile_of_order hij hj hbad hr
  rcases lt_or_ge (levels n).a 533316 with ha|ha
  · obtain ⟨hs, _, _, _, hbd⟩ := hl ha
    have hv := combined_valid ((lower_cases hij hj hbad).1 hr).1
    exact ⟨hs, weakAC hv hs, by omega⟩
  · obtain ⟨hs, _, _, hbd, _, hac⟩ := hu ha
    exact ⟨hs, by omega, hbd⟩

private theorem weakOverlap {x y : Quad} (hx : uniform x) (hy : uniform y) :
    2266000 ≤ min x.a y.a + min x.b y.b + min x.c y.c + min x.d y.d := by
  simp only [uniform, shared, Quad.LE, Quad.dot] at hx hy
  omega

end SixOverlap

theorem overlap2061_weak {n m j k : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨2,0,6,1⟩)
    (hik : 8 < k) (hk : k ≤ m/2)
    (hbad' : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (m.choose 8) (m.choose k))
    (hr' : residues m 3 = ⟨2,0,6,1⟩) :
    2266000 ≤ min (levels n).a (levels m).a + min (levels n).b (levels m).b +
      min (levels n).c (levels m).c + min (levels n).d (levels m).d :=
  SixOverlap.weakOverlap (SixOverlap.uniform_of_order hij hj hbad hr)
    (SixOverlap.uniform_of_order hik hk hbad' hr')

end Erdos699.Peaks.Eight.CommonPeaks
