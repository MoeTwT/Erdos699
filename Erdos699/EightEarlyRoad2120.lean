module

public import Erdos699.EightEarlyRoad2120Part0
public import Erdos699.EightEarlyRoad2120Part1
public import Erdos699.EightEarlyRoad2120Part2
public import Erdos699.EightEarlyRoad2120Poly
public import Erdos699.EightFirst

/-!
# Excluding 2120 using two prime powers at one position
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Road2120
open Slots Nine Nine.Combine Fourteen ProductBound

set_option Elab.async false
set_option exponentiation.threshold 1000000000
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000

private def rows : List Row := [
  Part0.cut0,
  Part0.cut1,
  Part0.cut2,
  Part0.cut3,
  Part0.cut4,
  Part0.cut5,
  Part0.cut6,
  Part0.cut7,
  Part0.cut8,
  Part0.cut9,
  Part0.cut10,
  Part0.cut11,
  Part1.cut12,
  Part1.cut13,
  Part1.cut14,
  Part1.cut15,
  Part1.cut16,
  Part1.cut17,
  Part1.cut18,
  Part1.cut19,
  Part1.cut20,
  Part1.cut21,
  Part1.cut22,
  Part1.cut23,
  Part2.cut24,
  Part2.cut25,
  Part2.cut26,
  Part2.cut27,
  Part2.cut28,
  Part2.cut29,
  Part2.cut30,
  Part2.cut31,
  Part2.cut32]

private theorem valid {n : ℕ} (hn : Facts n 2 5) :
    ProductTree.Valid rows (levels n) := by
  unfold ProductTree.Valid rows
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies]
  exact ⟨Part0.bound0 hn,
    Part0.bound1 hn,
    Part0.bound2 hn,
    Part0.bound3 hn,
    Part0.bound4 hn,
    Part0.bound5 hn,
    Part0.bound6 hn,
    Part0.bound7 hn,
    Part0.bound8 hn,
    Part0.bound9 hn,
    Part0.bound10 hn,
    Part0.bound11 hn,
    Part1.bound12 hn,
    Part1.bound13 hn,
    Part1.bound14 hn,
    Part1.bound15 hn,
    Part1.bound16 hn,
    Part1.bound17 hn,
    Part1.bound18 hn,
    Part1.bound19 hn,
    Part1.bound20 hn,
    Part1.bound21 hn,
    Part1.bound22 hn,
    Part1.bound23 hn,
    Part2.bound24 hn,
    Part2.bound25 hn,
    Part2.bound26 hn,
    Part2.bound27 hn,
    Part2.bound28 hn,
    Part2.bound29 hn,
    Part2.bound30 hn,
    Part2.bound31 hn,
    Part2.bound32 hn, fun _ => trivial⟩

private def tree2120 : ProductTree.Branch :=
  (.cut 17 ⟨0,657847,773593,0⟩
    (.tip 1 [])
    (.cut 16 ⟨731099,0,0,688246⟩
      (.cut 21 ⟨0,0,626040,751848⟩
        (.tip 1 [])
        (.tip 1 [])
        (.cut 23 ⟨211706,0,196627,787487⟩
          (.tip 1 [(27,11)])
          (.tip 1 [])
          (.cut 12 ⟨629210,0,0,883443⟩
            (.tip 1 [(27,9)])
            (.tip 1 [])
            (.tip 1 [])
            (.tip 1 [(27,7)]))
          (.tip 1 [(27,0)]))
        (.tip 1 [(27,0)]))
      (.tip 1 [])
      (.tip 1 [])
      (.tip 1 [(27,0)]))
    (.cut 16 ⟨731099,0,0,688246⟩
      (.cut 22 ⟨81879,0,380238,770764⟩
        (.cut 18 ⟨0,827437,539416,0⟩
          (.tip 1 [])
          (.cut 21 ⟨0,0,620967,756921⟩
            (.tip 1 [])
            (.tip 1 [])
            (.tip 1 [(27,11)])
            (.tip 1 [(27,10)]))
          (.cut 26 ⟨0,890214,0,835254⟩
            (.tip 1 [])
            (.tip 1 [(1,27),(27,11)])
            (.tip 1 [])
            (.tip 1 [(28,20)]))
          (.tip 1 []))
        (.tip 1 [])
        (.cut 12 ⟨629210,0,0,883443⟩
          (.cut 26 ⟨0,890214,0,835254⟩
            (.tip 1 [])
            (.cut 23 ⟨211706,0,184458,799652⟩
              (.tip 1 [(1,27),(27,11)])
              (.tip 1 [])
              (.cut 25 ⟨555290,0,0,943492⟩
                (.cut 27 ⟨0,874169,0,901392⟩
                  (.tip 1 [])
                  (.cut 9 ⟨89166,0,82815,971257⟩
                    (.tip 1 [(1,27),(27,9)])
                    (.tip 1 [])
                    (.cut 29 ⟨521827,840221,0,963971⟩
                      (.cut 28 ⟨513302,865949,0,969328⟩
                        (.tip 1 [(1,27),(27,9)])
                        (.tip 1 [(27,9)])
                        (.tip 1 [])
                        (.tip 1 [(1,27),(27,28)]))
                      (.tip 1 [(27,9)])
                      (.tip 1 [])
                      (.cut 28 ⟨526699,866039,0,955841⟩
                        (.tip 1 [(1,27),(27,28)])
                        (.cut 29 ⟨527107,840221,0,958691⟩
                          (.tip 1 [(27,28)])
                          (.tip 1 [(27,29)])
                          (.tip 1 [])
                          (.tip 1 [(27,6)]))
                        (.tip 1 [])
                        (.cut 25 ⟨553996,0,0,944786⟩
                          (.tip 1 [(1,27),(27,6)])
                          (.tip 1 [])
                          (.tip 1 [])
                          (.tip 1 [(1,27),(27,6)]))))
                    (.cut 29 ⟨527107,840221,0,958691⟩
                      (.cut 28 ⟨518928,866282,0,963370⟩
                        (.tip 1 [(1,27),(27,8)])
                        (.tip 1 [(27,4)])
                        (.tip 1 [])
                        (.tip 1 [(1,27),(27,4)]))
                      (.tip 1 [(27,4)])
                      (.tip 1 [])
                      (.cut 28 ⟨526699,868679,0,953201⟩
                        (.tip 1 [(1,27),(27,4)])
                        (.tip 1 [(27,6)])
                        (.tip 1 [])
                        (.tip 1 [(1,27),(27,6)]))))
                  (.tip 1 [])
                  (.tip 1 [(1,27),(27,5)]))
                (.tip 1 [])
                (.tip 1 [])
                (.cut 31 ⟨584209,762576,0,873987⟩
                  (.cut 30 ⟨556305,825654,0,870497⟩
                    (.tip 1 [(1,27),(27,5)])
                    (.tip 1 [(27,4)])
                    (.tip 1 [])
                    (.tip 1 [(1,26),(27,5)]))
                  (.cut 24 ⟨615240,0,0,930900⟩
                    (.tip 1 [(27,3)])
                    (.tip 1 [])
                    (.tip 1 [])
                    (.tip 1 [(27,3)]))
                  (.tip 1 [])
                  (.tip 1 [(1,26),(27,5)])))
              (.tip 1 [(27,5)]))
            (.tip 1 [])
            (.cut 20 ⟨0,962735,0,692104⟩
              (.tip 1 [])
              (.cut 3 ⟨425958,766742,176986,0⟩
                (.tip 1 [(1,26),(27,2)])
                (.tip 1 [(27,7)])
                (.tip 1 [(1,26),(27,2)])
                (.tip 1 []))
              (.tip 1 [])
              (.tip 1 [(1,20),(27,2)])))
          (.tip 1 [])
          (.tip 1 [])
          (.cut 13 ⟨672227,712606,0,0⟩
            (.cut 20 ⟨0,962736,0,692104⟩
              (.tip 1 [])
              (.cut 23 ⟨211706,0,196627,787483⟩
                (.tip 1 [(1,26),(27,23)])
                (.tip 1 [])
                (.cut 32 ⟨618473,784513,0,831609⟩
                  (.cut 26 ⟨0,890731,0,834736⟩
                    (.tip 1 [])
                    (.tip 1 [(1,26),(27,5)])
                    (.tip 1 [])
                    (.tip 1 [(1,20),(27,2)]))
                  (.cut 31 ⟨601414,760213,0,859143⟩
                    (.tip 1 [(27,3)])
                    (.tip 1 [(27,3)])
                    (.tip 1 [])
                    (.tip 1 [(27,3)]))
                  (.tip 1 [])
                  (.cut 14 ⟨633557,870616,0,0⟩
                    (.tip 1 [(1,20),(27,2)])
                    (.tip 1 [(27,6)])
                    (.tip 1 [])
                    (.tip 1 [])))
                (.cut 14 ⟨633557,870616,0,0⟩
                  (.tip 1 [(1,20),(27,2)])
                  (.cut 3 ⟨484708,691001,193971,0⟩
                    (.tip 1 [(27,6)])
                    (.tip 1 [(27,7)])
                    (.tip 1 [(27,6)])
                    (.tip 1 []))
                  (.tip 1 [])
                  (.tip 1 [])))
              (.tip 1 [])
              (.tip 1 [(1,20),(27,2)]))
            (.cut 15 ⟨707864,0,0,860098⟩
              (.tip 1 [(27,7)])
              (.tip 1 [])
              (.tip 1 [])
              (.tip 1 [(27,7)]))
            (.tip 1 [])
            (.tip 1 [])))
        (.cut 1 ⟨224398,711023,473913,0⟩
          (.cut 18 ⟨0,827437,539416,0⟩
            (.tip 1 [])
            (.tip 1 [(27,10)])
            (.cut 19 ⟨0,920631,402597,0⟩
              (.tip 1 [])
              (.tip 1 [(27,1)])
              (.tip 1 [(28,20)])
              (.tip 1 []))
            (.tip 1 []))
          (.cut 7 ⟨562629,548570,389007,0⟩
            (.cut 1 ⟨224398,663890,521037,0⟩
              (.tip 1 [(27,10)])
              (.tip 1 [(27,0)])
              (.tip 1 [(27,7)])
              (.tip 1 []))
            (.tip 1 [(27,0)])
            (.tip 1 [(27,7)])
            (.tip 1 []))
          (.cut 3 ⟨449301,728266,192115,0⟩
            (.cut 19 ⟨0,924860,398368,0⟩
              (.tip 1 [])
              (.cut 19 ⟨0,920631,402597,0⟩
                (.tip 1 [])
                (.tip 1 [(27,5)])
                (.tip 1 [(27,5)])
                (.tip 1 []))
              (.tip 1 [(1,20),(27,2)])
              (.tip 1 []))
            (.cut 13 ⟨674406,710423,0,0⟩
              (.tip 1 [(27,7)])
              (.tip 1 [(27,7)])
              (.tip 1 [])
              (.tip 1 []))
            (.cut 14 ⟨633558,870616,0,0⟩
              (.tip 1 [(1,20),(27,2)])
              (.tip 1 [(27,6)])
              (.tip 1 [])
              (.tip 1 []))
            (.tip 1 []))
          (.tip 1 [])))
      (.tip 1 [])
      (.tip 1 [])
      (.cut 13 ⟨674406,710427,0,0⟩
        (.cut 1 ⟨224398,711018,473908,0⟩
          (.cut 18 ⟨0,827437,539416,0⟩
            (.tip 1 [])
            (.tip 1 [(27,10)])
            (.tip 1 [(1,20),(27,1)])
            (.tip 1 []))
          (.tip 1 [(27,0)])
          (.cut 19 ⟨0,924860,398368,0⟩
            (.tip 1 [])
            (.tip 1 [(27,2)])
            (.tip 1 [(1,20),(27,2)])
            (.tip 1 []))
          (.tip 1 []))
        (.tip 1 [(27,0)])
        (.tip 1 [])
        (.tip 1 [])))
    (.tip 1 []))

private theorem check2120 :
    ProductTree.inspect rows ⟨27,28,27,28⟩ 67999000 ⟨999999,999999,999999,999999⟩ tree2120 = true := by
  decide +kernel

def excluded : List Quad := [⟨2,1,2,0⟩]

theorem impossible {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ r : ℕ, r.Prime ∧ 8 ≤ r ∧ r ∣ Nat.gcd (n.choose 8) (n.choose j))
    {pos : ℕ → ℕ} (ht : ∀ r, pos r < 8) (hd : ∀ r, top n 8 r ∣ n-pos r)
    (hw : Quad.pack pos ∈ excluded) : False := by
  obtain ⟨F,hF,hb,hv⟩ := Poly.witness hij hj
  have hl := numerical (M:=184) (E:=68) (C:=1926) hij hj hbad ht hd hF hb hv
    (by decide +kernel) (by decide) (by decide +kernel)
  have he : pos 2 = pos 5 := by
    simp only [excluded, List.mem_cons, List.not_mem_nil, or_false] at hw
    exact (congrArg Quad.a hw).trans (congrArg Quad.c hw).symm
  have hf := facts hij hj hbad ht hd (p:=2) (q:=5) (by decide) (by decide) (by decide) he
  have hu := levels_max (show 9 ≤ n by omega)
  simp only [excluded, List.mem_cons, List.not_mem_nil, or_false] at hw
  · have h := ProductTree.sound (valid hf) hu check2120
    rw [hw] at hl
    change 68000000 ≤ Quad.dot ⟨27,28,27,28⟩ (levels n) + 110 + 19 at hl
    clear * - h hl
    omega

end Erdos699.Peaks.Eight.Road2120
