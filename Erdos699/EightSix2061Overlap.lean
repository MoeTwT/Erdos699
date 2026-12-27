module

public import Erdos699.EightSix2061Lower132
public import Erdos699.EightBinomial2061
public import Erdos699.EightOverlapWeak2061
import all Erdos699.EightOverlapWeak2061

/-!
# A stronger overlap bound from the degree-132 polynomial

Three short rational certificates add lower bounds for the sums
over {2,3}, {2,5} and {2,3,5}. Together with the old complementary
bounds, they suffice for an overlap of 2302000 in every pair of rows.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Six2061
open Nine Nine.Combine CommonPeaks CommonPeaks.SixOverlap BinomialCuts

set_option Elab.async false
set_option exponentiation.threshold 1000000000
set_option maxRecDepth 60000
set_option maxHeartbeats 10000000

private def rows : List Row := combined ++ [cut0, cut1, cut2, cut3]

private theorem valid {n : ℕ} (hi : JointSlots.Input n ⟨2,0,6,1⟩) :
    ProductTree.Valid rows (levels n) := by
  unfold ProductTree.Valid rows
  rw [List.forall_mem_append]
  refine ⟨combined_valid hi,?_⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies]
  exact ⟨valid0 hi, valid1 hi, valid2 hi, valid3 hi, fun _ => trivial⟩

private def abcTree : ProductTree.Branch :=
  (.cut 3 ⟨490928,391918,0,857519⟩
    (.cut 20 ⟨0,890215,0,835254⟩
      (.tip 1 [])
      (.cut 56 ⟨0,0,423498,924815⟩
        (.tip 1 [])
        (.tip 1 [])
        (.cut 58 ⟨0,874169,0,901392⟩
          (.tip 1 [])
          (.tip 1 [(8,35),(10,58),(67,5)])
          (.tip 1 [])
          (.tip 1 [(10,58),(67,80)]))
        (.tip 1 [(8,34),(10,58),(67,80)]))
      (.tip 1 [])
      (.tip 1 [(8,34),(77,53)]))
    (.tip 1 [(8,35),(67,5)])
    (.tip 1 [])
    (.cut 45 ⟨537427,836146,0,754374⟩
      (.cut 59 ⟨0,924835,0,823132⟩
        (.tip 1 [])
        (.tip 1 [(8,34),(77,59)])
        (.tip 1 [])
        (.tip 1 [(8,34),(77,53)]))
      (.tip 1 [(8,34),(67,78)])
      (.tip 1 [])
      (.cut 8 ⟨569605,932532,0,0⟩
        (.tip 1 [(8,34),(77,53)])
        (.tip 1 [(8,30),(67,21)])
        (.tip 1 [])
        (.tip 1 []))))

private theorem abcChecked :
    ProductTree.inspect rows ⟨67,77,8,106⟩ 205279525 ⟨676110,999999,704635,999999⟩ abcTree = true := by
  decide +kernel

private theorem abcBound {x : Quad} (hv : ProductTree.Valid rows x)
    (hr : CommonPeaks.SixOverlap.shared x) (hl : 276999524 ≤ Quad.dot ⟨111,121,52,106⟩ x) :
    1630000 ≤ x.a + x.b + x.c := by
  have h := ProductTree.sound hv hr.2.1 abcChecked
  have hk := hr.1
  simp only [Quad.dot] at h hl
  simp only [Quad.LE] at hk
  clear * - h hl hk
  omega

private def acTree : ProductTree.Branch :=
  (.cut 20 ⟨0,890213,0,835254⟩
    (.tip 1 [])
    (.cut 3 ⟨490933,391918,0,857519⟩
      (.cut 61 ⟨0,0,462996,890067⟩
        (.tip 1 [])
        (.tip 1 [])
        (.cut 58 ⟨0,874169,0,901392⟩
          (.tip 1 [])
          (.cut 57 ⟨0,0,310119,976925⟩
            (.tip 1 [])
            (.tip 1 [])
            (.cut 81 ⟨439810,360739,0,912797⟩
              (.tip 1 [(16,57),(15,58),(75,5)])
              (.tip 1 [(16,57),(75,5)])
              (.tip 1 [])
              (.tip 1 [(31,58),(75,80)]))
            (.cut 56 ⟨0,0,423500,924815⟩
              (.tip 1 [])
              (.tip 1 [])
              (.cut 81 ⟨439810,360739,0,912797⟩
                (.cut 35 ⟨0,0,381351,970563⟩
                  (.tip 1 [])
                  (.tip 1 [])
                  (.tip 1 [(16,35),(15,58),(75,81)])
                  (.tip 1 [(16,35),(15,58),(75,81)]))
                (.tip 1 [(16,35),(75,5)])
                (.tip 1 [])
                (.tip 1 [(31,58),(75,80)]))
              (.tip 1 [(16,56),(15,58),(75,80)])))
          (.tip 1 [])
          (.tip 1 [(31,58),(75,80)]))
        (.cut 33 ⟨0,864375,509237,0⟩
          (.tip 1 [])
          (.tip 1 [(16,34),(75,47)])
          (.tip 1 [(30,20),(16,33),(75,47)])
          (.tip 1 [])))
      (.tip 1 [(16,35),(75,5)])
      (.tip 1 [])
      (.cut 45 ⟨537427,836146,0,754374⟩
        (.cut 33 ⟨0,864375,509237,0⟩
          (.tip 1 [])
          (.tip 1 [(16,34),(75,78)])
          (.tip 1 [(30,20),(16,33),(75,78)])
          (.tip 1 []))
        (.cut 46 ⟨592511,469553,0,798932⟩
          (.tip 1 [(16,34),(75,78)])
          (.tip 1 [(16,34),(75,78)])
          (.tip 1 [])
          (.tip 1 [(16,34),(75,41)]))
        (.tip 1 [])
        (.tip 1 [(16,30),(75,21)])))
    (.tip 1 [])
    (.cut 45 ⟨537427,836146,0,754374⟩
      (.cut 52 ⟨0,924860,398373,0⟩
        (.tip 1 [])
        (.cut 33 ⟨0,867327,506283,0⟩
          (.tip 1 [])
          (.tip 1 [(16,34),(75,2)])
          (.tip 1 [(106,59),(15,55)])
          (.tip 1 []))
        (.cut 60 ⟨0,958117,0,727642⟩
          (.tip 1 [])
          (.cut 59 ⟨0,924835,0,823132⟩
            (.tip 1 [])
            (.tip 1 [(106,59)])
            (.tip 1 [])
            (.tip 1 [(30,59),(16,52),(75,77)]))
          (.tip 1 [])
          (.tip 1 [(106,53),(15,52)]))
        (.tip 1 []))
      (.cut 40 ⟨0,812620,576123,0⟩
        (.tip 1 [])
        (.tip 1 [(16,34),(75,41)])
        (.tip 1 [(16,32),(75,41)])
        (.tip 1 []))
      (.tip 1 [])
      (.cut 8 ⟨568709,933429,0,0⟩
        (.cut 52 ⟨0,924860,398373,0⟩
          (.tip 1 [])
          (.tip 1 [(16,30)])
          (.tip 1 [(106,53),(15,8)])
          (.tip 1 []))
        (.cut 55 ⟨0,899802,448681,0⟩
          (.tip 1 [])
          (.cut 27 ⟨633557,870616,0,0⟩
            (.tip 1 [(16,30),(75,54)])
            (.tip 1 [(16,30),(75,21)])
            (.tip 1 [])
            (.tip 1 []))
          (.cut 54 ⟨629008,888453,0,0⟩
            (.tip 1 [(16,55),(75,71)])
            (.tip 1 [(75,21)])
            (.tip 1 [])
            (.tip 1 []))
          (.tip 1 []))
        (.tip 1 [])
        (.tip 1 []))))

private theorem acChecked :
    ProductTree.inspect rows ⟨75,121,16,106⟩ 248487525 ⟨676110,999999,704635,999999⟩ acTree = true := by
  decide +kernel

private theorem acBound {x : Quad} (hv : ProductTree.Valid rows x)
    (hr : CommonPeaks.SixOverlap.shared x) (hl : 276999524 ≤ Quad.dot ⟨111,121,52,106⟩ x) :
    792000 ≤ x.a + x.c := by
  have h := ProductTree.sound hv hr.2.1 acChecked
  have hk := hr.1
  simp only [Quad.dot] at h hl
  simp only [Quad.LE] at hk
  clear * - h hl hk
  omega

private def abTree : ProductTree.Branch :=
  (.cut 61 ⟨0,0,463510,889548⟩
    (.tip 1 [])
    (.tip 1 [])
    (.cut 35 ⟨0,0,388642,963272⟩
      (.tip 1 [])
      (.tip 1 [])
      (.cut 57 ⟨0,0,312255,974789⟩
        (.tip 1 [])
        (.tip 1 [])
        (.tip 1 [(52,57),(1,5)])
        (.tip 1 [(52,35),(1,5)]))
      (.cut 56 ⟨0,0,423498,924815⟩
        (.tip 1 [])
        (.tip 1 [])
        (.tip 1 [(52,35),(1,80)])
        (.tip 1 [(52,56),(1,80)])))
    (.cut 63 ⟨0,0,570096,843358⟩
      (.tip 1 [])
      (.tip 1 [])
      (.tip 1 [(52,63),(1,53)])
      (.cut 34 ⟨0,0,617177,764490⟩
        (.tip 1 [])
        (.tip 1 [])
        (.tip 1 [(52,34),(1,53)])
        (.tip 1 [(52,34),(1,53)]))))

private theorem abChecked :
    ProductTree.inspect rows ⟨1,1,52,106⟩ 126799371 ⟨676110,999999,704635,999999⟩ abTree = true := by
  decide +kernel

private theorem abBound {x : Quad} (hv : ProductTree.Valid rows x)
    (hr : CommonPeaks.SixOverlap.shared x) (hl : 276999524 ≤ Quad.dot ⟨111,121,52,106⟩ x) :
    1272000 ≤ x.a + x.b := by
  have h := ProductTree.sound hv hr.2.1 abChecked
  have hk := hr.1
  simp only [Quad.dot] at h hl
  simp only [Quad.LE] at hk
  clear * - h hl hk
  omega

private def strong (x : Quad) : Prop :=
  uniform x ∧ 1630000 ≤ x.a + x.b + x.c ∧ 792000 ≤ x.a + x.c ∧ 1272000 ≤ x.a + x.b

private theorem stronger {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨2,0,6,1⟩) : strong (levels n) := by
  have hx := uniform_of_order hij hj hbad hr
  have hv := valid ((lower_cases hij hj hbad).1 hr).1
  have hl := lower132 hij hj hbad hr
  exact ⟨hx,abcBound hv hx.1 hl,acBound hv hx.1 hl,abBound hv hx.1 hl⟩

private theorem pair {x y : Quad} (hx : strong x) (hy : strong y) :
    2302000 ≤ min x.a y.a + min x.b y.b + min x.c y.c + min x.d y.d := by
  simp only [strong, uniform, CommonPeaks.SixOverlap.shared, Quad.LE, Quad.dot] at hx hy
  omega

theorem overlap {n m j k : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨2,0,6,1⟩)
    (hik : 8 < k) (hk : k ≤ m/2)
    (hbad' : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (m.choose 8) (m.choose k))
    (hr' : residues m 3 = ⟨2,0,6,1⟩) :
    2302000 ≤ min (levels n).a (levels m).a + min (levels n).b (levels m).b +
      min (levels n).c (levels m).c + min (levels n).d (levels m).d :=
  pair (stronger hij hj hbad hr) (stronger hik hk hbad' hr')

end Erdos699.Peaks.Eight.Six2061
