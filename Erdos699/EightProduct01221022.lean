module

public import Erdos699.EightProduct01221022Part0
public import Erdos699.EightProduct01221022Part1
public import Erdos699.EightProduct01221022Poly

/-!
# Excluding 0122 and 1022 using two prime powers at one position
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Product01221022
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
  Part1.cut21]

private theorem valid {n : ℕ} (hn : Facts n 5 7) :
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
    Part1.bound21 hn, fun _ => trivial⟩

private def tree0122 : ProductTree.Branch :=
  (.cut 11 ⟨706527,710477,0,0⟩
    (.cut 9 ⟨569605,932531,0,0⟩
      (.cut 13 ⟨0,748166,628844,0⟩
        (.tip 1 [])
        (.tip 1 [(37,0)])
        (.cut 21 ⟨0,886000,0,906061⟩
          (.tip 1 [])
          (.tip 1 [(37,0)])
          (.tip 1 [])
          (.cut 5 ⟨0,679716,206192,483409⟩
            (.tip 1 [])
            (.tip 1 [(37,0)])
            (.tip 1 [(37,6),(14,9)])
            (.tip 1 [(37,8),(14,9)])))
        (.tip 1 []))
      (.cut 10 ⟨661464,852255,0,0⟩
        (.cut 13 ⟨0,748169,628844,0⟩
          (.tip 1 [])
          (.tip 1 [(37,0)])
          (.cut 8 ⟨0,787283,428637,161602⟩
            (.tip 1 [])
            (.tip 1 [(37,0)])
            (.cut 21 ⟨0,886000,0,906061⟩
              (.tip 1 [])
              (.cut 12 ⟨628595,0,0,884909⟩
                (.tip 1 [(37,0)])
                (.tip 1 [])
                (.tip 1 [])
                (.tip 1 [(37,6),(14,10)]))
              (.tip 1 [])
              (.cut 5 ⟨0,679716,169491,520103⟩
                (.tip 1 [])
                (.tip 1 [(37,0)])
                (.tip 1 [(37,6),(14,10)])
                (.tip 1 [(37,8),(14,10)])))
            (.tip 1 [(37,8),(14,10)]))
          (.tip 1 []))
        (.tip 1 [(37,0),(51,11)])
        (.tip 1 [])
        (.tip 1 []))
      (.tip 1 [])
      (.tip 1 []))
    (.cut 16 ⟨902613,617534,0,0⟩
      (.cut 15 ⟨872613,683273,0,0⟩
        (.cut 14 ⟨734081,0,0,696630⟩
          (.tip 1 [(37,0),(51,11)])
          (.tip 1 [])
          (.tip 1 [])
          (.cut 17 ⟨800113,0,714514,0⟩
            (.tip 1 [(37,0),(51,11)])
            (.tip 1 [])
            (.cut 3 ⟨0,532569,485524,149731⟩
              (.tip 1 [])
              (.tip 1 [(37,0)])
              (.cut 5 ⟨0,634122,215085,520103⟩
                (.tip 1 [])
                (.tip 1 [(37,0)])
                (.tip 1 [(37,5),(14,11)])
                (.cut 7 ⟨0,601489,443596,140923⟩
                  (.tip 1 [])
                  (.tip 1 [(37,7)])
                  (.tip 1 [(37,5),(14,11)])
                  (.tip 1 [(37,7),(14,11)])))
              (.tip 1 [(37,7),(14,11)]))
            (.tip 1 [])))
        (.cut 14 ⟨734081,0,0,696630⟩
          (.tip 1 [(37,0)])
          (.tip 1 [])
          (.tip 1 [])
          (.cut 17 ⟨800113,0,714514,0⟩
            (.tip 1 [(37,0)])
            (.tip 1 [])
            (.cut 3 ⟨0,523633,494469,149731⟩
              (.tip 1 [])
              (.tip 1 [(37,0)])
              (.cut 5 ⟨0,634120,215085,520103⟩
                (.tip 1 [])
                (.cut 2 ⟨0,557632,232904,563191⟩
                  (.tip 1 [])
                  (.tip 1 [(37,0)])
                  (.tip 1 [(37,4)])
                  (.cut 7 ⟨0,599012,446076,140923⟩
                    (.tip 1 [])
                    (.tip 1 [(37,0)])
                    (.tip 1 [(37,2)])
                    (.tip 1 [(37,7)])))
                (.tip 1 [(37,5),(14,18)])
                (.cut 7 ⟨0,601489,443599,140923⟩
                  (.tip 1 [])
                  (.tip 1 [(37,7)])
                  (.tip 1 [(37,5),(14,18)])
                  (.tip 1 [(37,7),(14,18)])))
              (.tip 1 [(37,7),(14,18)]))
            (.tip 1 [])))
        (.tip 1 [])
        (.tip 1 []))
      (.cut 19 ⟨939111,547592,0,0⟩
        (.cut 14 ⟨734081,0,0,696630⟩
          (.tip 1 [(37,0)])
          (.tip 1 [])
          (.tip 1 [])
          (.cut 17 ⟨800113,0,714514,0⟩
            (.tip 1 [(37,0)])
            (.tip 1 [])
            (.cut 3 ⟨0,522730,495365,149731⟩
              (.tip 1 [])
              (.tip 1 [(37,0)])
              (.cut 2 ⟨0,557630,232904,563191⟩
                (.tip 1 [])
                (.tip 1 [(37,0)])
                (.tip 1 [(37,4)])
                (.cut 7 ⟨0,589022,456064,140923⟩
                  (.tip 1 [])
                  (.tip 1 [(37,1)])
                  (.tip 1 [(37,1)])
                  (.tip 1 [(37,7)])))
              (.tip 1 [(37,7)]))
            (.tip 1 [])))
        (.cut 14 ⟨734081,0,0,696630⟩
          (.tip 1 [(37,0)])
          (.tip 1 [])
          (.tip 1 [])
          (.cut 17 ⟨800113,0,714514,0⟩
            (.tip 1 [(37,0)])
            (.tip 1 [])
            (.cut 20 ⟨933111,0,0,664959⟩
              (.tip 1 [(37,0)])
              (.tip 1 [])
              (.tip 1 [])
              (.cut 4 ⟨0,504773,273997,605937⟩
                (.tip 1 [])
                (.tip 1 [(37,0)])
                (.tip 1 [(37,4)])
                (.cut 1 ⟨924024,0,452829,501213⟩
                  (.tip 1 [(37,0)])
                  (.tip 1 [])
                  (.tip 1 [(37,1)])
                  (.cut 3 ⟨0,522727,495365,149731⟩
                    (.tip 1 [])
                    (.tip 1 [(37,0)])
                    (.tip 1 [(37,1)])
                    (.tip 1 [(37,3)])))))
            (.tip 1 [])))
        (.tip 1 [])
        (.tip 1 []))
      (.tip 1 [])
      (.tip 1 []))
    (.tip 1 [])
    (.tip 1 []))

private theorem check0122 :
    ProductTree.inspect rows ⟨51,51,37,37⟩ 114999000 ⟨999999,999999,999999,999999⟩ tree0122 = true := by
  decide +kernel

def excluded : List Quad := [⟨0,1,2,2⟩, ⟨1,0,2,2⟩]

theorem impossible {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ r : ℕ, r.Prime ∧ 8 ≤ r ∧ r ∣ Nat.gcd (n.choose 8) (n.choose j))
    {pos : ℕ → ℕ} (ht : ∀ r, pos r < 8) (hd : ∀ r, top n 8 r ∣ n-pos r)
    (hw : Quad.pack pos ∈ excluded) : False := by
  obtain ⟨F,hF,hb,hv⟩ := Poly.witness hij hj
  have hl := numerical (M:=306) (E:=115) (C:=3382) hij hj hbad ht hd hF hb hv
    (by decide +kernel) (by decide) (by decide +kernel)
  have he : pos 5 = pos 7 := by
    simp only [excluded, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with hw|hw <;>
      exact (congrArg Quad.c hw).trans (congrArg Quad.d hw).symm
  have hf := facts hij hj hbad ht hd (p:=5) (q:=7) (by decide) (by decide) (by decide) he
  have hu := levels_max (show 9 ≤ n by omega)
  simp only [excluded, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with hw|hw
  · have h := ProductTree.sound (valid hf) hu check0122
    rw [hw] at hl
    change 115000000 ≤ Quad.dot ⟨51,51,37,37⟩ (levels n) + 176 + 33 at hl
    clear * - h hl
    omega
  · have h := ProductTree.sound (valid hf) hu check0122
    rw [hw] at hl
    change 115000000 ≤ Quad.dot ⟨51,51,37,37⟩ (levels n) + 176 + 33 at hl
    clear * - h hl
    omega

end Erdos699.Peaks.Eight.Product01221022
