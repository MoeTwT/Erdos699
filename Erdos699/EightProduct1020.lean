module

public import Erdos699.EightProduct1020Part0
public import Erdos699.EightProduct1020Part1
public import Erdos699.EightProduct1020Poly

/-!
# Excluding 1020 using two prime powers at one position
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Product1020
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

private def tree1020 : ProductTree.Branch :=
  (.cut 14 ⟨757176,0,728731,0⟩
    (.cut 11 ⟨625141,0,894024,0⟩
      (.cut 16 ⟨0,0,698234,734441⟩
        (.tip 1 [])
        (.tip 1 [])
        (.tip 1 [(61,0)])
        (.cut 15 ⟨0,647666,778290,0⟩
          (.tip 1 [])
          (.cut 6 ⟨0,260644,852423,230832⟩
            (.tip 1 [])
            (.cut 9 ⟨0,0,818809,645023⟩
              (.tip 1 [])
              (.tip 1 [])
              (.tip 1 [(51,9)])
              (.tip 1 [(51,6)]))
            (.tip 1 [(61,0)])
            (.tip 1 [(51,6)]))
          (.tip 1 [(61,0)])
          (.tip 1 [])))
      (.tip 1 [])
      (.cut 20 ⟨720113,0,794566,0⟩
        (.cut 16 ⟨0,0,698234,734441⟩
          (.tip 1 [])
          (.tip 1 [])
          (.tip 1 [(61,0)])
          (.cut 15 ⟨0,647666,778286,0⟩
            (.tip 1 [])
            (.cut 6 ⟨0,260644,852427,230832⟩
              (.tip 1 [])
              (.cut 9 ⟨0,0,812523,651309⟩
                (.tip 1 [])
                (.tip 1 [])
                (.cut 19 ⟨0,0,787613,682980⟩
                  (.tip 1 [])
                  (.tip 1 [])
                  (.tip 1 [(61,4)])
                  (.tip 1 [(61,2)]))
                (.tip 1 [(51,6)]))
              (.cut 1 ⟨603833,390628,0,345949⟩
                (.tip 1 [(61,0)])
                (.cut 19 ⟨0,0,787613,682980⟩
                  (.tip 1 [])
                  (.tip 1 [])
                  (.cut 2 ⟨671376,129616,0,684106⟩
                    (.tip 1 [(61,0)])
                    (.tip 1 [(61,4)])
                    (.tip 1 [])
                    (.tip 1 [(61,1)]))
                  (.cut 9 ⟨0,0,813445,650388⟩
                    (.tip 1 [])
                    (.tip 1 [])
                    (.cut 2 ⟨681493,129616,0,673989⟩
                      (.tip 1 [(51,7),(10,1)])
                      (.tip 1 [(61,2)])
                      (.tip 1 [])
                      (.tip 1 [(61,1)]))
                    (.cut 9 ⟨0,0,818809,645023⟩
                      (.tip 1 [])
                      (.tip 1 [])
                      (.tip 1 [(61,1)])
                      (.tip 1 [(61,1)]))))
                (.tip 1 [])
                (.tip 1 [(61,1)]))
              (.tip 1 [(51,6),(10,1)]))
            (.cut 8 ⟨672707,711560,0,0⟩
              (.tip 1 [(61,0)])
              (.cut 1 ⟨603833,390628,0,345949⟩
                (.tip 1 [(61,0)])
                (.cut 2 ⟨671376,129616,0,684106⟩
                  (.tip 1 [(61,0)])
                  (.tip 1 [(61,4)])
                  (.tip 1 [])
                  (.tip 1 [(61,1)]))
                (.tip 1 [])
                (.tip 1 [(61,1)]))
              (.tip 1 [])
              (.tip 1 []))
            (.tip 1 [])))
        (.tip 1 [])
        (.cut 8 ⟨672707,711560,0,0⟩
          (.tip 1 [(61,0)])
          (.cut 16 ⟨0,0,698230,734441⟩
            (.tip 1 [])
            (.tip 1 [])
            (.tip 1 [(61,0)])
            (.cut 1 ⟨603834,390628,0,345949⟩
              (.tip 1 [(61,0)])
              (.cut 2 ⟨681493,129616,0,673989⟩
                (.tip 1 [(61,0)])
                (.tip 1 [(2,14),(61,4)])
                (.tip 1 [])
                (.tip 1 [(2,14),(61,1)]))
              (.tip 1 [])
              (.tip 1 [(2,14),(61,1)])))
          (.tip 1 [])
          (.tip 1 []))
        (.tip 1 []))
      (.tip 1 []))
    (.tip 1 [])
    (.cut 10 ⟨897482,0,620842,0⟩
      (.cut 8 ⟨672706,711560,0,0⟩
        (.tip 1 [(61,0)])
        (.cut 17 ⟨734081,0,0,696630⟩
          (.tip 1 [(61,0)])
          (.tip 1 [])
          (.tip 1 [])
          (.cut 1 ⟨603829,390628,0,345949⟩
            (.tip 1 [(61,0)])
            (.cut 4 ⟨777596,133105,0,627274⟩
              (.tip 1 [(2,14),(61,1)])
              (.tip 1 [(2,12),(61,4)])
              (.tip 1 [])
              (.tip 1 [(2,12),(61,5)]))
            (.tip 1 [])
            (.cut 12 ⟨847384,0,697390,0⟩
              (.tip 1 [(2,12),(61,3)])
              (.tip 1 [])
              (.tip 1 [(2,10),(61,5)])
              (.tip 1 []))))
        (.tip 1 [])
        (.tip 1 []))
      (.tip 1 [])
      (.cut 8 ⟨673417,710849,0,0⟩
        (.tip 1 [(61,0)])
        (.cut 17 ⟨734081,0,0,696630⟩
          (.tip 1 [(61,0)])
          (.tip 1 [])
          (.tip 1 [])
          (.cut 1 ⟨651919,351355,0,337136⟩
            (.tip 1 [(61,0)])
            (.cut 4 ⟨777596,133105,0,627271⟩
              (.tip 1 [(61,1)])
              (.tip 1 [(2,13),(61,4)])
              (.tip 1 [])
              (.cut 13 ⟨966202,0,545866,0⟩
                (.tip 1 [(2,10),(61,5)])
                (.tip 1 [])
                (.tip 1 [(2,13),(61,5)])
                (.tip 1 [])))
            (.tip 1 [])
            (.cut 18 ⟨902613,617534,0,0⟩
              (.tip 1 [(2,10),(61,5)])
              (.tip 1 [(2,13),(61,5)])
              (.tip 1 [])
              (.tip 1 []))))
        (.tip 1 [])
        (.tip 1 []))
      (.tip 1 []))
    (.tip 1 []))

private theorem check1020 :
    ProductTree.inspect rows ⟨63,61,51,61⟩ 144999000 ⟨999999,999999,999999,999999⟩ tree1020 = true := by
  decide +kernel

def excluded : List Quad := [⟨1,0,2,0⟩]

theorem impossible {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ r : ℕ, r.Prime ∧ 8 ≤ r ∧ r ∣ Nat.gcd (n.choose 8) (n.choose j))
    {pos : ℕ → ℕ} (ht : ∀ r, pos r < 8) (hd : ∀ r, top n 8 r ∣ n-pos r)
    (hw : Quad.pack pos ∈ excluded) : False := by
  obtain ⟨F,hF,hb,hv⟩ := Poly.witness hij hj
  have hl := numerical (M:=376) (E:=145) (C:=4080) hij hj hbad ht hd hF hb hv
    (by decide +kernel) (by decide) (by decide +kernel)
  have he : pos 3 = pos 7 := by
    simp only [excluded, List.mem_cons, List.not_mem_nil, or_false] at hw
    exact (congrArg Quad.b hw).trans (congrArg Quad.d hw).symm
  have hf := facts hij hj hbad ht hd (p:=3) (q:=7) (by decide) (by decide) (by decide) he
  have hu := levels_max (show 9 ≤ n by omega)
  simp only [excluded, List.mem_cons, List.not_mem_nil, or_false] at hw
  · have h := ProductTree.sound (valid hf) hu check1020
    rw [hw] at hl
    change 145000000 ≤ Quad.dot ⟨63,61,51,61⟩ (levels n) + 236 + 40 at hl
    clear * - h hl
    omega

end Erdos699.Peaks.Eight.Product1020
