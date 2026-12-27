module

public import Erdos699.EightProduct0201Part0
public import Erdos699.EightProduct0201Part1
public import Erdos699.EightProduct0201Poly

/-!
# Excluding 0201 using two prime powers at one position
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Product0201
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
    Part1.bound21 hn, fun _ => trivial⟩

private def tree0201 : ProductTree.Branch :=
  (.cut 14 ⟨0,647520,778335,0⟩
    (.tip 1 [])
    (.cut 18 ⟨750184,0,0,677547⟩
      (.cut 21 ⟨0,0,626040,751850⟩
        (.tip 1 [])
        (.tip 1 [])
        (.cut 9 ⟨197671,0,183591,829141⟩
          (.tip 1 [(51,11)])
          (.tip 1 [])
          (.cut 13 ⟨630422,0,0,883082⟩
            (.tip 1 [(51,12)])
            (.tip 1 [])
            (.tip 1 [])
            (.tip 1 [(51,9),(25,6)]))
          (.cut 10 ⟨342670,0,318262,668041⟩
            (.tip 1 [(51,11)])
            (.tip 1 [])
            (.tip 1 [(26,10),(50,6)])
            (.tip 1 [(76,0)])))
        (.tip 1 [(76,0)]))
      (.tip 1 [])
      (.tip 1 [])
      (.tip 1 [(76,0)]))
    (.cut 18 ⟨750184,0,0,677547⟩
      (.cut 9 ⟨197671,0,183591,829133⟩
        (.cut 21 ⟨0,0,620966,756921⟩
          (.tip 1 [])
          (.tip 1 [])
          (.cut 20 ⟨0,931804,0,902036⟩
            (.tip 1 [])
            (.cut 12 ⟨148954,0,138344,941658⟩
              (.cut 19 ⟨0,851127,520866,0⟩
                (.tip 1 [])
                (.tip 1 [(51,11),(25,7)])
                (.tip 1 [(25,19),(51,12)])
                (.tip 1 []))
              (.tip 1 [])
              (.tip 1 [(51,12)])
              (.cut 9 ⟨170622,0,183591,856182⟩
                (.tip 1 [(51,11),(25,7)])
                (.tip 1 [])
                (.tip 1 [(51,9)])
                (.tip 1 [(51,11),(25,7)])))
            (.tip 1 [])
            (.cut 20 ⟨0,965564,0,868276⟩
              (.tip 1 [])
              (.cut 19 ⟨0,851129,520866,0⟩
                (.tip 1 [])
                (.tip 1 [(51,11),(25,7)])
                (.tip 1 [(25,19),(51,11)])
                (.tip 1 []))
              (.tip 1 [])
              (.cut 19 ⟨0,851128,520866,0⟩
                (.tip 1 [])
                (.tip 1 [(51,11),(25,7)])
                (.tip 1 [(25,19),(51,11)])
                (.tip 1 []))))
          (.cut 19 ⟨0,851129,520866,0⟩
            (.tip 1 [])
            (.tip 1 [(51,11),(25,7)])
            (.tip 1 [(25,19),(51,11)])
            (.tip 1 [])))
        (.tip 1 [])
        (.cut 13 ⟨630422,0,0,883082⟩
          (.cut 20 ⟨0,931804,0,902036⟩
            (.tip 1 [])
            (.cut 1 ⟨466674,739661,129257,0⟩
              (.tip 1 [(26,12),(50,4)])
              (.tip 1 [(51,12),(25,1)])
              (.cut 16 ⟨609726,0,0,947054⟩
                (.cut 3 ⟨540526,852175,76870,0⟩
                  (.tip 1 [(26,12),(50,3)])
                  (.tip 1 [(26,12),(50,3)])
                  (.cut 5 ⟨562003,890754,52669,0⟩
                    (.tip 1 [(50,5)])
                    (.tip 1 [(26,16),(50,5)])
                    (.tip 1 [(26,16),(50,2)])
                    (.tip 1 []))
                  (.tip 1 []))
                (.tip 1 [])
                (.tip 1 [])
                (.cut 3 ⟨540526,852178,76872,0⟩
                  (.tip 1 [(50,3)])
                  (.tip 1 [(26,16),(50,3)])
                  (.tip 1 [(26,16),(50,2)])
                  (.tip 1 [])))
              (.tip 1 []))
            (.tip 1 [])
            (.cut 3 ⟨532570,851265,85739,0⟩
              (.tip 1 [(26,9),(50,4)])
              (.tip 1 [(26,9),(50,3)])
              (.cut 20 ⟨0,965564,0,868276⟩
                (.tip 1 [])
                (.tip 1 [(26,13),(50,2)])
                (.tip 1 [])
                (.tip 1 [(50,8)]))
              (.tip 1 [])))
          (.tip 1 [])
          (.tip 1 [])
          (.cut 15 ⟨670085,747391,0,0⟩
            (.cut 3 ⟨540526,846469,82584,0⟩
              (.tip 1 [(26,9),(50,4)])
              (.tip 1 [(26,9),(50,3)])
              (.cut 2 ⟨587996,927167,34668,0⟩
                (.tip 1 [(50,8)])
                (.tip 1 [(26,13),(50,2)])
                (.cut 20 ⟨0,973598,0,860241⟩
                  (.tip 1 [])
                  (.tip 1 [(50,20),(1,13)])
                  (.tip 1 [])
                  (.tip 1 [(50,8)]))
                (.tip 1 []))
              (.tip 1 []))
            (.cut 17 ⟨716808,0,0,833345⟩
              (.cut 15 ⟨698267,719209,0,0⟩
                (.tip 1 [(26,9),(50,1)])
                (.cut 15 ⟨707326,710148,0,0⟩
                  (.tip 1 [(26,9),(50,6)])
                  (.tip 1 [(26,9),(50,6)])
                  (.tip 1 [])
                  (.tip 1 []))
                (.tip 1 [])
                (.tip 1 []))
              (.tip 1 [])
              (.tip 1 [])
              (.cut 15 ⟨707326,710148,0,0⟩
                (.tip 1 [(26,9),(50,1)])
                (.tip 1 [(26,18),(50,6)])
                (.tip 1 [])
                (.tip 1 [])))
            (.tip 1 [])
            (.tip 1 [])))
        (.cut 1 ⟨466674,598034,270896,0⟩
          (.cut 19 ⟨0,851129,520866,0⟩
            (.tip 1 [])
            (.cut 11 ⟨136158,0,632300,613213⟩
              (.tip 1 [(51,11),(25,7)])
              (.tip 1 [])
              (.cut 10 ⟨342670,0,318262,668034⟩
                (.cut 11 ⟨136158,0,545593,699922⟩
                  (.tip 1 [(51,11),(25,7)])
                  (.tip 1 [])
                  (.tip 1 [(51,10),(25,7)])
                  (.tip 1 [(26,11),(50,7)]))
                (.tip 1 [])
                (.tip 1 [(26,10),(50,3)])
                (.cut 1 ⟨366236,698463,270896,0⟩
                  (.tip 1 [(26,11),(50,7)])
                  (.tip 1 [(26,0),(50,1)])
                  (.tip 1 [(50,1)])
                  (.tip 1 [])))
              (.cut 7 ⟨267762,705658,621726,0⟩
                (.tip 1 [(26,0),(50,7)])
                (.tip 1 [(76,0)])
                (.tip 1 [(26,0),(50,3)])
                (.tip 1 [])))
            (.cut 1 ⟨325037,739661,270896,0⟩
              (.cut 11 ⟨136158,0,481020,764490⟩
                (.tip 1 [(25,19),(51,11)])
                (.tip 1 [])
                (.tip 1 [(26,10),(50,4)])
                (.tip 1 [(26,10),(50,4)]))
              (.tip 1 [(26,10),(50,1)])
              (.tip 1 [(26,10),(50,4)])
              (.tip 1 []))
            (.tip 1 []))
          (.cut 10 ⟨342670,0,318262,668041⟩
            (.tip 1 [(25,0),(51,11)])
            (.tip 1 [])
            (.tip 1 [(51,10),(25,6)])
            (.tip 1 [(76,0)]))
          (.cut 15 ⟨670085,747391,0,0⟩
            (.cut 1 ⟨466674,739661,129255,0⟩
              (.tip 1 [(26,10),(50,4)])
              (.tip 1 [(26,10),(50,1)])
              (.cut 5 ⟨562003,887913,55513,0⟩
                (.tip 1 [(50,8)])
                (.tip 1 [(50,5)])
                (.tip 1 [(50,8)])
                (.tip 1 []))
              (.tip 1 []))
            (.cut 18 ⟨725720,0,0,702011⟩
              (.tip 1 [(26,10),(50,1)])
              (.tip 1 [])
              (.tip 1 [])
              (.tip 1 [(26,18),(50,1)]))
            (.tip 1 [])
            (.tip 1 []))
          (.tip 1 [])))
      (.tip 1 [])
      (.tip 1 [])
      (.cut 15 ⟨707326,710154,0,0⟩
        (.cut 19 ⟨0,851129,520866,0⟩
          (.tip 1 [])
          (.cut 6 ⟨529848,581363,389007,0⟩
            (.cut 7 ⟨267762,705660,621726,0⟩
              (.cut 11 ⟨136158,0,632300,613208⟩
                (.tip 1 [(51,11),(25,7)])
                (.tip 1 [])
                (.tip 1 [(26,11),(50,7)])
                (.tip 1 [(26,0),(50,7)]))
              (.tip 1 [(76,0)])
              (.cut 1 ⟨404341,660358,270896,0⟩
                (.tip 1 [(26,11),(50,7)])
                (.tip 1 [(76,0)])
                (.tip 1 [(50,3)])
                (.tip 1 []))
              (.tip 1 []))
            (.tip 1 [(76,0)])
            (.tip 1 [(26,0),(50,6)])
            (.tip 1 []))
          (.cut 1 ⟨453749,614563,267289,0⟩
            (.cut 1 ⟨325038,739661,270896,0⟩
              (.tip 1 [(50,4)])
              (.tip 1 [(26,10),(50,1)])
              (.tip 1 [(50,4)])
              (.tip 1 []))
            (.tip 1 [(76,0)])
            (.tip 1 [(50,8)])
            (.tip 1 []))
          (.tip 1 []))
        (.tip 1 [(76,0)])
        (.tip 1 [])
        (.tip 1 [])))
    (.tip 1 []))

private theorem check0201 :
    ProductTree.inspect rows ⟨76,50,76,51⟩ 146999000 ⟨999999,999999,999999,999999⟩ tree0201 = true := by
  decide +kernel

def excluded : List Quad := [⟨0,2,0,1⟩]

theorem impossible {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ r : ℕ, r.Prime ∧ 8 ≤ r ∧ r ∣ Nat.gcd (n.choose 8) (n.choose j))
    {pos : ℕ → ℕ} (ht : ∀ r, pos r < 8) (hd : ∀ r, top n 8 r ∣ n-pos r)
    (hw : Quad.pack pos ∈ excluded) : False := by
  obtain ⟨F,hF,hb,hv⟩ := Poly.witness hij hj (large hij hj hbad)
  have hl := numerical (M:=382) (E:=147) (C:=4639) hij hj hbad ht hd hF hb hv
    (by decide +kernel) (by decide) (by decide +kernel)
  have he : pos 2 = pos 5 := by
    simp only [excluded, List.mem_cons, List.not_mem_nil, or_false] at hw
    exact (congrArg Quad.a hw).trans (congrArg Quad.c hw).symm
  have hf := facts hij hj hbad ht hd (p:=2) (q:=5) (by decide) (by decide) (by decide) he
  have hu := levels_max (show 9 ≤ n by omega)
  simp only [excluded, List.mem_cons, List.not_mem_nil, or_false] at hw
  · have h := ProductTree.sound (valid hf) hu check0201
    rw [hw] at hl
    change 147000000 ≤ Quad.dot ⟨76,50,76,51⟩ (levels n) + 253 + 46 at hl
    clear * - h hl
    omega

end Erdos699.Peaks.Eight.Product0201
