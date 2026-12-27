module

public import Erdos699.EightProduct2010Part0
public import Erdos699.EightProduct2010Part1
public import Erdos699.EightProduct2010Poly

/-!
# Excluding 2010 using two prime powers at one position
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Product2010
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

private theorem valid {n : ℕ} (hn : Facts n 3 7) :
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

private def tree2010 : ProductTree.Branch :=
  (.cut 13 ⟨730528,0,755498,0⟩
    (.cut 17 ⟨624772,0,894598,0⟩
      (.cut 14 ⟨0,703054,720370,0⟩
        (.tip 1 [])
        (.cut 16 ⟨0,0,734913,705130⟩
          (.tip 1 [])
          (.tip 1 [])
          (.tip 1 [(45,0)])
          (.cut 7 ⟨0,261812,829704,231867⟩
            (.tip 1 [])
            (.cut 24 ⟨0,0,843933,615352⟩
              (.tip 1 [])
              (.tip 1 [])
              (.tip 1 [(45,22)])
              (.tip 1 [(45,6)]))
            (.tip 1 [(45,0)])
            (.cut 15 ⟨0,654592,777922,0⟩
              (.tip 1 [])
              (.tip 1 [(45,6)])
              (.tip 1 [(45,15)])
              (.tip 1 []))))
        (.tip 1 [(45,0)])
        (.tip 1 []))
      (.tip 1 [])
      (.cut 14 ⟨0,703054,720369,0⟩
        (.tip 1 [])
        (.cut 16 ⟨0,0,734912,705130⟩
          (.tip 1 [])
          (.tip 1 [])
          (.tip 1 [(45,0)])
          (.cut 7 ⟨0,261812,829704,231867⟩
            (.tip 1 [])
            (.cut 24 ⟨0,0,838192,621093⟩
              (.tip 1 [])
              (.tip 1 [])
              (.cut 23 ⟨0,0,813455,648069⟩
                (.tip 1 [])
                (.tip 1 [])
                (.tip 1 [(3,22),(42,5)])
                (.tip 1 [(24,7),(21,18),(21,25)]))
              (.tip 1 [(45,6)]))
            (.cut 8 ⟨0,349054,702650,309130⟩
              (.tip 1 [])
              (.cut 8 ⟨0,285528,766178,309130⟩
                (.tip 1 [])
                (.cut 23 ⟨0,0,813455,648069⟩
                  (.tip 1 [])
                  (.tip 1 [])
                  (.cut 22 ⟨0,0,791380,683055⟩
                    (.tip 1 [])
                    (.tip 1 [])
                    (.tip 1 [(3,22),(42,5)])
                    (.cut 10 ⟨0,276847,804774,325548⟩
                      (.tip 1 [])
                      (.tip 1 [(3,10),(42,25)])
                      (.tip 1 [(3,10),(42,25)])
                      (.tip 1 [(45,10)])))
                  (.tip 1 [(24,9),(21,18),(21,1)]))
                (.tip 1 [(3,8),(42,1)])
                (.tip 1 [(45,8)]))
              (.tip 1 [(45,0)])
              (.cut 15 ⟨0,654590,777922,0⟩
                (.tip 1 [])
                (.tip 1 [(3,10),(42,1)])
                (.tip 1 [(3,8),(42,1)])
                (.tip 1 [])))
            (.cut 15 ⟨0,654591,777922,0⟩
              (.tip 1 [])
              (.tip 1 [(45,6)])
              (.tip 1 [(3,15),(42,1)])
              (.tip 1 []))))
        (.tip 1 [(45,0)])
        (.tip 1 []))
      (.tip 1 []))
    (.tip 1 [])
    (.cut 20 ⟨883972,0,642642,0⟩
      (.cut 12 ⟨759906,0,726202,0⟩
        (.cut 11 ⟨672707,711560,0,0⟩
          (.tip 1 [(45,0)])
          (.cut 1 ⟨603837,390628,0,345949⟩
            (.tip 1 [(45,0)])
            (.cut 21 ⟨731098,0,0,688246⟩
              (.cut 16 ⟨0,0,734913,705130⟩
                (.tip 1 [])
                (.tip 1 [])
                (.tip 1 [(45,0)])
                (.tip 1 [(3,0),(42,1)]))
              (.tip 1 [])
              (.tip 1 [])
              (.tip 1 [(3,0),(42,1)]))
            (.tip 1 [])
            (.tip 1 [(3,0),(42,1)]))
          (.tip 1 [])
          (.tip 1 []))
        (.tip 1 [])
        (.cut 11 ⟨672705,711560,0,0⟩
          (.tip 1 [(45,0)])
          (.cut 21 ⟨731098,0,0,688246⟩
            (.tip 1 [(45,0)])
            (.tip 1 [])
            (.tip 1 [])
            (.cut 1 ⟨603827,390628,0,345949⟩
              (.tip 1 [(45,0)])
              (.cut 1 ⟨739072,255388,0,345949⟩
                (.tip 1 [(3,0),(42,1)])
                (.tip 1 [(42,3)])
                (.tip 1 [])
                (.tip 1 [(3,8),(42,1)]))
              (.tip 1 [])
              (.cut 19 ⟨819869,0,704855,0⟩
                (.tip 1 [(3,0),(42,4)])
                (.tip 1 [])
                (.cut 1 ⟨739073,390628,0,210710⟩
                  (.tip 1 [(3,0),(42,1)])
                  (.tip 1 [(3,8),(42,1)])
                  (.tip 1 [])
                  (.cut 4 ⟨823683,435169,0,181041⟩
                    (.tip 1 [(42,4)])
                    (.tip 1 [(42,4)])
                    (.tip 1 [])
                    (.tip 1 [(42,11)])))
                (.tip 1 []))))
          (.tip 1 [])
          (.tip 1 []))
        (.tip 1 []))
      (.tip 1 [])
      (.cut 11 ⟨673417,710848,0,0⟩
        (.tip 1 [(45,0)])
        (.cut 21 ⟨731102,0,0,688246⟩
          (.tip 1 [(45,0)])
          (.tip 1 [])
          (.tip 1 [])
          (.cut 1 ⟨630695,366163,0,343561⟩
            (.tip 1 [(45,0)])
            (.cut 4 ⟨823683,230816,0,385395⟩
              (.tip 1 [(3,0),(42,4)])
              (.tip 1 [(42,3)])
              (.tip 1 [])
              (.tip 1 [(42,4)]))
            (.tip 1 [])
            (.tip 1 [(3,0),(42,2)])))
        (.tip 1 [])
        (.tip 1 []))
      (.tip 1 []))
    (.tip 1 []))

private theorem check2010 :
    ProductTree.inspect rows ⟨42,45,45,45⟩ 108999000 ⟨999999,999999,999999,999999⟩ tree2010 = true := by
  decide +kernel

def excluded : List Quad := [⟨2,0,1,0⟩]

theorem impossible {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ r : ℕ, r.Prime ∧ 8 ≤ r ∧ r ∣ Nat.gcd (n.choose 8) (n.choose j))
    {pos : ℕ → ℕ} (ht : ∀ r, pos r < 8) (hd : ∀ r, top n 8 r ∣ n-pos r)
    (hw : Quad.pack pos ∈ excluded) : False := by
  obtain ⟨F,hF,hb,hv⟩ := Poly.witness hij hj
  have hl := numerical (M:=293) (E:=109) (C:=3116) hij hj hbad ht hd hF hb hv
    (by decide +kernel) (by decide) (by decide +kernel)
  have he : pos 3 = pos 7 := by
    simp only [excluded, List.mem_cons, List.not_mem_nil, or_false] at hw
    exact (congrArg Quad.b hw).trans (congrArg Quad.d hw).symm
  have hf := facts hij hj hbad ht hd (p:=3) (q:=7) (by decide) (by decide) (by decide) he
  have hu := levels_max (show 9 ≤ n by omega)
  simp only [excluded, List.mem_cons, List.not_mem_nil, or_false] at hw
  · have h := ProductTree.sound (valid hf) hu check2010
    rw [hw] at hl
    change 109000000 ≤ Quad.dot ⟨42,45,45,45⟩ (levels n) + 177 + 31 at hl
    clear * - h hl
    omega

end Erdos699.Peaks.Eight.Product2010
