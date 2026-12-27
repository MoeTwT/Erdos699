module

public import Erdos699.EightProduct1210Part0
public import Erdos699.EightProduct1210Part1
public import Erdos699.EightProduct1210Poly

/-!
# Excluding 1210 using two prime powers at one position
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Product1210
open Slots Nine Nine.Combine Fourteen ProductBound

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
  Part0.cut12,
  Part0.cut13,
  Part0.cut14,
  Part0.cut15,
  Part0.cut16,
  Part0.cut17,
  Part1.cut18,
  Part1.cut19,
  Part1.cut20,
  Part1.cut21,
  Part1.cut22,
  Part1.cut23,
  Part1.cut24,
  Part1.cut25]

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
    Part0.bound12 hn,
    Part0.bound13 hn,
    Part0.bound14 hn,
    Part0.bound15 hn,
    Part0.bound16 hn,
    Part0.bound17 hn,
    Part1.bound18 hn,
    Part1.bound19 hn,
    Part1.bound20 hn,
    Part1.bound21 hn,
    Part1.bound22 hn,
    Part1.bound23 hn,
    Part1.bound24 hn,
    Part1.bound25 hn, fun _ => trivial⟩

private def tree1210 : ProductTree.Branch :=
  (.cut 21 ⟨731101,0,0,688246⟩
    (.cut 16 ⟨0,673998,757182,0⟩
      (.tip 1 [])
      (.cut 25 ⟨81879,0,380238,770769⟩
        (.cut 11 ⟨0,0,632300,764490⟩
          (.tip 1 [])
          (.tip 1 [])
          (.tip 1 [(104,11)])
          (.tip 1 [(7,0),(104,11)]))
        (.tip 1 [])
        (.cut 15 ⟨628595,0,0,884909⟩
          (.cut 9 ⟨163064,0,151449,881100⟩
            (.tip 1 [(104,9)])
            (.tip 1 [])
            (.tip 1 [(104,9)])
            (.tip 1 [(29,10),(82,7)]))
          (.tip 1 [])
          (.tip 1 [])
          (.cut 12 ⟨708421,0,0,858458⟩
            (.tip 1 [(29,10),(82,7)])
            (.tip 1 [])
            (.tip 1 [])
            (.tip 1 [(29,0),(82,7)])))
        (.tip 1 [(111,0)]))
      (.cut 25 ⟨81879,0,380238,770769⟩
        (.cut 11 ⟨0,0,632300,764490⟩
          (.tip 1 [])
          (.tip 1 [])
          (.cut 23 ⟨0,882435,0,907305⟩
            (.tip 1 [])
            (.tip 1 [(7,22),(104,11)])
            (.tip 1 [])
            (.tip 1 [(7,22),(104,11)]))
          (.tip 1 [(7,16),(104,11)]))
        (.tip 1 [])
        (.cut 10 ⟨342670,0,216699,769597⟩
          (.cut 23 ⟨0,882435,0,907305⟩
            (.tip 1 [])
            (.tip 1 [(104,10),(7,3)])
            (.tip 1 [])
            (.tip 2 [(75,24),(133,10),(89,4)]))
          (.tip 1 [])
          (.cut 15 ⟨628595,0,0,884909⟩
            (.cut 23 ⟨0,882435,0,907305⟩
              (.tip 1 [])
              (.cut 13 ⟨560085,0,0,967334⟩
                (.cut 9 ⟨163064,0,127626,904932⟩
                  (.tip 1 [(104,9)])
                  (.tip 1 [])
                  (.tip 1 [(29,9),(82,3)])
                  (.tip 1 [(29,9),(82,3)]))
                (.tip 1 [])
                (.tip 1 [])
                (.cut 9 ⟨163064,0,143428,889131⟩
                  (.tip 1 [(104,9)])
                  (.tip 1 [])
                  (.cut 20 ⟨609726,0,0,947054⟩
                    (.cut 5 ⟨519217,818049,95864,0⟩
                      (.tip 1 [(29,9),(82,5)])
                      (.tip 1 [(29,9),(82,5)])
                      (.cut 2 ⟨540526,854108,74938,0⟩
                        (.tip 1 [(82,2)])
                        (.cut 19 ⟨603725,0,0,960929⟩
                          (.tip 1 [(29,19),(82,2)])
                          (.tip 1 [])
                          (.tip 1 [])
                          (.tip 1 [(29,19),(82,2)]))
                        (.cut 19 ⟨603725,0,0,960929⟩
                          (.tip 1 [(29,19),(82,3)])
                          (.tip 1 [])
                          (.tip 1 [])
                          (.tip 1 [(29,19),(82,3)]))
                        (.tip 1 []))
                      (.tip 1 []))
                    (.tip 1 [])
                    (.tip 1 [])
                    (.cut 5 ⟨519217,818052,95866,0⟩
                      (.tip 1 [(29,9),(82,5)])
                      (.tip 1 [(29,9),(82,5)])
                      (.cut 2 ⟨540526,854107,74939,0⟩
                        (.tip 1 [(82,2)])
                        (.cut 20 ⟨613359,0,0,943421⟩
                          (.tip 1 [(29,20),(82,2)])
                          (.tip 1 [])
                          (.tip 1 [])
                          (.tip 1 [(29,15),(82,2)]))
                        (.cut 20 ⟨613359,0,0,943421⟩
                          (.tip 1 [(29,20),(82,3)])
                          (.tip 1 [])
                          (.tip 1 [])
                          (.cut 6 ⟨546952,866898,66415,0⟩
                            (.tip 1 [(82,6)])
                            (.tip 1 [(29,15),(82,6)])
                            (.tip 1 [(29,15),(82,3)])
                            (.tip 1 [])))
                        (.tip 1 []))
                      (.tip 1 [])))
                  (.tip 1 [(29,9),(82,3)])))
              (.tip 1 [])
              (.cut 5 ⟨511045,822940,99149,0⟩
                (.tip 1 [(29,9),(82,4)])
                (.tip 1 [(29,9),(82,5)])
                (.cut 14 ⟨569605,932532,0,0⟩
                  (.tip 1 [(82,8)])
                  (.cut 3 ⟨556020,879514,59983,0⟩
                    (.tip 1 [(82,3)])
                    (.tip 1 [(29,15),(82,3)])
                    (.cut 23 ⟨0,885284,0,904455⟩
                      (.tip 1 [])
                      (.tip 1 [(82,23),(22,15)])
                      (.tip 1 [])
                      (.tip 1 [(29,15),(82,3)]))
                    (.tip 1 []))
                  (.tip 1 [])
                  (.tip 1 []))
                (.tip 1 [])))
            (.tip 1 [])
            (.tip 1 [])
            (.cut 17 ⟨672225,712606,0,0⟩
              (.cut 18 ⟨633558,870616,0,0⟩
                (.cut 5 ⟨513527,822940,96668,0⟩
                  (.tip 1 [(29,9),(82,4)])
                  (.tip 1 [(29,9),(82,5)])
                  (.cut 14 ⟨569605,932532,0,0⟩
                    (.tip 1 [(82,8)])
                    (.tip 1 [(29,15),(82,3)])
                    (.tip 1 [])
                    (.tip 1 []))
                  (.tip 1 []))
                (.cut 5 ⟨519217,770888,143027,0⟩
                  (.tip 1 [(29,9),(82,5)])
                  (.tip 1 [(29,9),(82,1)])
                  (.cut 5 ⟨519217,813262,100658,0⟩
                    (.tip 1 [(82,5)])
                    (.tip 1 [(29,15),(82,5)])
                    (.tip 1 [(29,15),(82,6)])
                    (.tip 1 []))
                  (.tip 1 []))
                (.tip 1 [])
                (.tip 1 []))
              (.cut 12 ⟨708421,0,0,858458⟩
                (.cut 7 ⟨667412,657093,175690,0⟩
                  (.tip 1 [(29,9),(82,7)])
                  (.tip 1 [(29,9),(82,7)])
                  (.tip 1 [(29,9),(82,7)])
                  (.tip 1 []))
                (.tip 1 [])
                (.tip 1 [])
                (.cut 7 ⟨670145,655523,174530,0⟩
                  (.tip 1 [(29,10),(82,7)])
                  (.tip 1 [(29,12),(82,7)])
                  (.tip 1 [(29,12),(82,7)])
                  (.tip 1 [])))
              (.tip 1 [])
              (.tip 1 [])))
          (.cut 18 ⟨633805,870368,0,0⟩
            (.tip 1 [(29,10),(82,8)])
            (.cut 17 ⟨672223,712606,0,0⟩
              (.tip 1 [(29,10),(82,1)])
              (.tip 1 [(29,0),(82,7)])
              (.tip 1 [])
              (.tip 1 []))
            (.tip 1 [])
            (.tip 1 [])))
        (.cut 22 ⟨0,827436,539416,0⟩
          (.tip 1 [])
          (.cut 10 ⟨342670,0,318262,668038⟩
            (.cut 11 ⟨136158,0,620564,624955⟩
              (.tip 1 [(7,16),(104,11)])
              (.tip 1 [])
              (.tip 1 [(104,11),(7,5)])
              (.tip 1 [(111,0)]))
            (.tip 1 [])
            (.tip 1 [(29,10),(82,1)])
            (.cut 17 ⟨672224,712606,0,0⟩
              (.cut 7 ⟨507180,604022,389007,0⟩
                (.cut 11 ⟨136158,0,632300,613208⟩
                  (.tip 1 [(7,16),(104,11)])
                  (.tip 1 [])
                  (.tip 1 [(29,0),(82,5)])
                  (.tip 1 [(111,0)]))
                (.tip 1 [(111,0)])
                (.tip 1 [(29,0),(82,1)])
                (.tip 1 []))
              (.tip 1 [(111,0)])
              (.tip 1 [])
              (.tip 1 [])))
          (.cut 5 ⟨481411,662005,289726,0⟩
            (.cut 5 ⟨332849,798897,301396,0⟩
              (.tip 1 [(29,10),(82,4)])
              (.tip 1 [(29,10),(82,5)])
              (.tip 1 [(29,10),(82,4)])
              (.tip 1 []))
            (.tip 1 [(111,0)])
            (.cut 18 ⟨633805,870368,0,0⟩
              (.tip 1 [(29,10),(82,8)])
              (.tip 1 [(29,10),(82,6)])
              (.tip 1 [])
              (.tip 1 []))
            (.tip 1 []))
          (.tip 1 [])))
      (.tip 1 []))
    (.tip 1 [])
    (.tip 1 [])
    (.cut 16 ⟨0,673998,757182,0⟩
      (.tip 1 [])
      (.tip 1 [(111,0)])
      (.cut 17 ⟨674406,710427,0,0⟩
        (.cut 22 ⟨0,827436,539416,0⟩
          (.tip 1 [])
          (.cut 7 ⟨508434,602766,389007,0⟩
            (.cut 11 ⟨136158,0,632300,613212⟩
              (.tip 1 [(7,16),(104,11)])
              (.tip 1 [])
              (.tip 1 [(29,0),(82,5)])
              (.tip 1 [(111,0)]))
            (.tip 1 [(111,0)])
            (.tip 1 [(29,0),(82,1)])
            (.tip 1 []))
          (.cut 5 ⟨443841,687894,301396,0⟩
            (.tip 1 [(29,10),(82,4)])
            (.tip 1 [(29,0),(82,7)])
            (.tip 1 [(29,10),(82,8)])
            (.tip 1 []))
          (.tip 1 []))
        (.tip 1 [(111,0)])
        (.tip 1 [])
        (.tip 1 []))
      (.tip 1 [])))

private theorem check1210 :
    ProductTree.inspect rows ⟨111,82,111,104⟩ 246999000 ⟨999999,999999,999999,999999⟩ tree1210 = true := by
  decide +kernel

def excluded : List Quad := [⟨1,2,1,0⟩]

theorem impossible {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ r : ℕ, r.Prime ∧ 8 ≤ r ∧ r ∣ Nat.gcd (n.choose 8) (n.choose j))
    {pos : ℕ → ℕ} (ht : ∀ r, pos r < 8) (hd : ∀ r, top n 8 r ∣ n-pos r)
    (hw : Quad.pack pos ∈ excluded) : False := by
  obtain ⟨F,hF,hb,hv⟩ := Poly.witness hij hj (large hij hj hbad)
  have hl := numerical (M:=666) (E:=247) (C:=8862) hij hj hbad ht hd hF hb hv
    (by decide +kernel) (by decide) (by decide +kernel)
  have he : pos 2 = pos 5 := by
    simp only [excluded, List.mem_cons, List.not_mem_nil, or_false] at hw
    exact (congrArg Quad.a hw).trans (congrArg Quad.c hw).symm
  have hf := facts hij hj hbad ht hd (p:=2) (q:=5) (by decide) (by decide) (by decide) he
  have hu := levels_max (show 9 ≤ n by omega)
  simp only [excluded, List.mem_cons, List.not_mem_nil, or_false] at hw
  · have h := ProductTree.sound (valid hf) hu check1210
    rw [hw] at hl
    change 247000000 ≤ Quad.dot ⟨111,82,111,104⟩ (levels n) + 408 + 88 at hl
    clear * - h hl
    omega

end Erdos699.Peaks.Eight.Product1210
