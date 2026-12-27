module

public import Erdos699.EightProduct0121Part0
public import Erdos699.EightProduct0121Part1
public import Erdos699.EightProduct0121Poly

/-!
# Excluding 0121 using two prime powers at one position
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Product0121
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
  Part1.cut20]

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
    Part1.bound20 hn, fun _ => trivial⟩

private def tree0121 : ProductTree.Branch :=
  (.cut 14 ⟨757176,0,728732,0⟩
    (.cut 12 ⟨607705,0,916403,0⟩
      (.cut 15 ⟨546158,0,944096,0⟩
        (.tip 1 [(35,0),(32,15)])
        (.tip 1 [])
        (.tip 1 [(35,0),(32,12)])
        (.tip 1 []))
      (.tip 1 [])
      (.cut 10 ⟨729886,0,756326,0⟩
        (.cut 11 ⟨692029,0,856451,0⟩
          (.cut 17 ⟨0,0,734910,705130⟩
            (.tip 1 [])
            (.tip 1 [])
            (.tip 1 [(35,0)])
            (.cut 16 ⟨0,647666,778289,0⟩
              (.tip 1 [])
              (.cut 5 ⟨0,379270,721003,335890⟩
                (.tip 1 [])
                (.cut 7 ⟨0,0,818809,645023⟩
                  (.tip 1 [])
                  (.tip 1 [])
                  (.tip 1 [(3,0),(32,5)])
                  (.tip 1 [(32,5),(3,1)]))
                (.tip 1 [(35,0)])
                (.tip 1 [(32,5),(3,1)]))
              (.tip 1 [(35,0)])
              (.tip 1 [])))
          (.tip 1 [])
          (.cut 17 ⟨0,0,734910,705130⟩
            (.tip 1 [])
            (.tip 1 [])
            (.tip 1 [(35,0)])
            (.cut 6 ⟨672704,711560,0,0⟩
              (.cut 16 ⟨0,647666,778289,0⟩
                (.tip 1 [])
                (.cut 5 ⟨0,379270,721001,335890⟩
                  (.tip 1 [])
                  (.tip 1 [(3,0),(32,5)])
                  (.tip 1 [(35,0)])
                  (.tip 1 [(32,5),(3,1)]))
                (.tip 1 [(35,0)])
                (.tip 1 []))
              (.cut 5 ⟨0,379270,721001,335890⟩
                (.tip 1 [])
                (.cut 7 ⟨0,0,812523,651309⟩
                  (.tip 1 [])
                  (.tip 1 [])
                  (.cut 20 ⟨0,0,787613,682980⟩
                    (.tip 1 [])
                    (.tip 1 [])
                    (.tip 1 [(12,10),(35,1)])
                    (.tip 1 [(12,10),(35,1)]))
                  (.tip 1 [(10,5),(22,11),(25,1)]))
                (.tip 1 [(35,0)])
                (.tip 1 [(10,5),(22,11),(25,1)]))
              (.tip 1 [])
              (.tip 1 [])))
          (.tip 1 []))
        (.tip 1 [])
        (.cut 14 ⟨753362,0,732545,0⟩
          (.cut 6 ⟨672704,711560,0,0⟩
            (.tip 1 [(35,0)])
            (.cut 1 ⟨603828,390628,0,345949⟩
              (.tip 1 [(35,0)])
              (.cut 18 ⟨734081,0,0,696630⟩
                (.tip 1 [(35,0),(32,10)])
                (.tip 1 [])
                (.tip 1 [])
                (.tip 1 [(12,10),(35,1)]))
              (.tip 1 [])
              (.tip 1 [(12,10),(35,1)]))
            (.tip 1 [])
            (.tip 1 []))
          (.tip 1 [])
          (.tip 1 [(35,0),(32,14)])
          (.tip 1 []))
        (.tip 1 []))
      (.tip 1 []))
    (.tip 1 [])
    (.cut 8 ⟨877928,0,656905,0⟩
      (.cut 6 ⟨672705,711560,0,0⟩
        (.tip 1 [(35,0)])
        (.cut 18 ⟨734081,0,0,696630⟩
          (.tip 1 [(35,0)])
          (.tip 1 [])
          (.tip 1 [])
          (.cut 1 ⟨623952,370507,0,345949⟩
            (.tip 1 [(35,0)])
            (.cut 3 ⟨809721,123253,0,605037⟩
              (.cut 1 ⟨730431,264032,0,345949⟩
                (.tip 1 [(35,1)])
                (.tip 1 [(12,14),(35,3)])
                (.tip 1 [])
                (.tip 1 [(12,14),(35,1)]))
              (.tip 1 [(12,9),(35,3)])
              (.tip 1 [])
              (.tip 1 [(12,9),(35,4)]))
            (.tip 1 [])
            (.cut 9 ⟨840708,0,691896,0⟩
              (.tip 1 [(12,9),(35,2)])
              (.tip 1 [])
              (.tip 1 [(12,8),(35,4)])
              (.tip 1 []))))
        (.tip 1 [])
        (.tip 1 []))
      (.tip 1 [])
      (.cut 18 ⟨734081,0,0,696630⟩
        (.tip 1 [(35,0)])
        (.tip 1 [])
        (.tip 1 [])
        (.cut 6 ⟨673417,710852,0,0⟩
          (.tip 1 [(35,0)])
          (.cut 1 ⟨710486,322076,0,307854⟩
            (.tip 1 [(35,0)])
            (.cut 3 ⟨839852,123253,0,574906⟩
              (.tip 1 [(35,2)])
              (.tip 1 [(12,13),(35,3)])
              (.tip 1 [])
              (.cut 13 ⟨966202,0,545866,0⟩
                (.tip 1 [(12,8),(35,4)])
                (.tip 1 [])
                (.tip 1 [(12,13),(35,4)])
                (.tip 1 [])))
            (.tip 1 [])
            (.cut 19 ⟨902613,617534,0,0⟩
              (.tip 1 [(12,8),(35,4)])
              (.cut 13 ⟨966202,0,545866,0⟩
                (.tip 1 [(12,8),(35,4)])
                (.tip 1 [])
                (.tip 1 [(12,13),(35,4)])
                (.tip 1 []))
              (.tip 1 [])
              (.tip 1 [])))
          (.tip 1 [])
          (.tip 1 [])))
      (.tip 1 []))
    (.tip 1 []))

private theorem check0121 :
    ProductTree.inspect rows ⟨47,35,32,35⟩ 93999000 ⟨999999,999999,999999,999999⟩ tree0121 = true := by
  decide +kernel

def excluded : List Quad := [⟨0,1,2,1⟩]

theorem impossible {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ r : ℕ, r.Prime ∧ 8 ≤ r ∧ r ∣ Nat.gcd (n.choose 8) (n.choose j))
    {pos : ℕ → ℕ} (ht : ∀ r, pos r < 8) (hd : ∀ r, top n 8 r ∣ n-pos r)
    (hw : Quad.pack pos ∈ excluded) : False := by
  obtain ⟨F,hF,hb,hv⟩ := Poly.witness hij hj
  have hl := numerical (M:=237) (E:=94) (C:=2567) hij hj hbad ht hd hF hb hv
    (by decide +kernel) (by decide) (by decide +kernel)
  have he : pos 3 = pos 7 := by
    simp only [excluded, List.mem_cons, List.not_mem_nil, or_false] at hw
    exact (congrArg Quad.b hw).trans (congrArg Quad.d hw).symm
  have hf := facts hij hj hbad ht hd (p:=3) (q:=7) (by decide) (by decide) (by decide) he
  have hu := levels_max (show 9 ≤ n by omega)
  simp only [excluded, List.mem_cons, List.not_mem_nil, or_false] at hw
  · have h := ProductTree.sound (valid hf) hu check0121
    rw [hw] at hl
    change 94000000 ≤ Quad.dot ⟨47,35,32,35⟩ (levels n) + 149 + 25 at hl
    clear * - h hl
    omega

end Erdos699.Peaks.Eight.Product0121
