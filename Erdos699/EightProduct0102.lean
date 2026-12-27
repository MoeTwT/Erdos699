module

public import Erdos699.EightProduct0102Part0
public import Erdos699.EightProduct0102Part1
public import Erdos699.EightProduct0102Poly

/-!
# Excluding 0102 using two prime powers at one position
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Product0102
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

private def tree0102 : ProductTree.Branch :=
  (.cut 18 ⟨0,664158,775990,0⟩
    (.tip 1 [])
    (.cut 23 ⟨0,0,795113,680246⟩
      (.tip 1 [])
      (.tip 1 [])
      (.cut 21 ⟨734081,0,0,696630⟩
        (.cut 9 ⟨197671,0,183591,829129⟩
          (.cut 22 ⟨0,0,625113,755099⟩
            (.tip 1 [])
            (.tip 1 [])
            (.tip 1 [(38,11)])
            (.tip 1 [(24,18),(38,11)]))
          (.tip 1 [])
          (.cut 17 ⟨630422,0,0,883081⟩
            (.tip 1 [(38,9)])
            (.tip 1 [])
            (.tip 1 [])
            (.tip 1 [(15,9),(47,2)]))
          (.cut 10 ⟨342670,0,318262,668034⟩
            (.cut 22 ⟨0,0,625113,755099⟩
              (.tip 1 [])
              (.tip 1 [])
              (.tip 1 [(38,11)])
              (.tip 1 [(24,0),(38,11)]))
            (.tip 1 [])
            (.tip 1 [(15,10),(47,2)])
            (.tip 1 [(62,0)])))
        (.tip 1 [])
        (.tip 1 [])
        (.tip 1 [(62,0)]))
      (.tip 1 [(62,0)]))
    (.cut 14 ⟨673417,710852,0,0⟩
      (.cut 9 ⟨197671,0,183591,829142⟩
        (.cut 19 ⟨0,772648,619087,0⟩
          (.tip 1 [])
          (.cut 22 ⟨0,0,625113,755099⟩
            (.tip 1 [])
            (.tip 1 [])
            (.tip 1 [(24,19),(38,11)])
            (.tip 1 [(24,19),(38,11)]))
          (.cut 15 ⟨0,884160,492845,0⟩
            (.tip 1 [])
            (.cut 11 ⟨97881,0,519297,764490⟩
              (.tip 1 [(24,15),(38,12)])
              (.tip 1 [])
              (.tip 1 [(24,15),(38,12)])
              (.tip 1 [(38,11),(24,7)]))
            (.cut 20 ⟨0,905616,442867,0⟩
              (.tip 1 [])
              (.tip 1 [(24,15),(38,12)])
              (.tip 1 [(24,20),(38,12)])
              (.tip 1 []))
            (.tip 1 []))
          (.tip 1 []))
        (.tip 1 [])
        (.cut 17 ⟨628595,0,0,884909⟩
          (.cut 25 ⟨0,913402,0,902741⟩
            (.tip 1 [])
            (.cut 13 ⟨560085,0,0,967335⟩
              (.tip 1 [(15,9),(47,3)])
              (.tip 1 [])
              (.tip 1 [])
              (.cut 5 ⟨501794,795325,103957,0⟩
                (.tip 1 [(15,9),(47,5)])
                (.tip 1 [(15,9),(47,5)])
                (.cut 24 ⟨0,880659,0,951852⟩
                  (.tip 1 [])
                  (.tip 1 [(15,13),(47,4)])
                  (.tip 1 [])
                  (.tip 1 [(15,17),(47,3)]))
                (.tip 1 [])))
            (.tip 1 [])
            (.cut 4 ⟨533190,874147,88186,0⟩
              (.tip 1 [(15,9),(47,6)])
              (.tip 1 [(15,9),(47,4)])
              (.cut 3 ⟨572289,907056,42751,0⟩
                (.tip 1 [(47,8)])
                (.tip 1 [(15,17),(47,3)])
                (.tip 1 [(15,17),(47,8)])
                (.tip 1 []))
              (.tip 1 [])))
          (.tip 1 [])
          (.tip 1 [])
          (.cut 16 ⟨629210,887967,0,0⟩
            (.cut 4 ⟨533618,873900,87999,0⟩
              (.tip 1 [(15,9),(47,6)])
              (.tip 1 [(15,9),(47,4)])
              (.tip 1 [(15,17),(47,8)])
              (.tip 1 []))
            (.cut 5 ⟨501794,789978,109309,0⟩
              (.tip 1 [(15,9),(47,5)])
              (.tip 1 [(15,9),(47,5)])
              (.tip 1 [(15,17),(47,4)])
              (.tip 1 []))
            (.tip 1 [])
            (.tip 1 [])))
        (.cut 20 ⟨0,899803,448681,0⟩
          (.tip 1 [])
          (.cut 1 ⟨375940,589541,218226,0⟩
            (.cut 11 ⟨136158,0,632300,613209⟩
              (.cut 19 ⟨0,765795,625940,0⟩
                (.tip 1 [])
                (.tip 1 [(24,19),(38,11)])
                (.tip 1 [(38,11),(24,7)])
                (.tip 1 []))
              (.tip 1 [])
              (.cut 10 ⟨302079,0,318262,708632⟩
                (.cut 15 ⟨0,884158,492845,0⟩
                  (.tip 1 [])
                  (.tip 1 [(38,11),(24,7)])
                  (.tip 1 [(38,10),(24,7)])
                  (.tip 1 []))
                (.tip 1 [])
                (.tip 1 [(38,10),(24,4)])
                (.cut 7 ⟨267762,783354,544025,0⟩
                  (.tip 1 [(15,11),(47,7)])
                  (.tip 1 [(38,11),(24,7)])
                  (.tip 1 [(15,10),(47,3)])
                  (.tip 1 [])))
              (.cut 19 ⟨0,765795,625940,0⟩
                (.tip 1 [])
                (.tip 1 [(62,0)])
                (.tip 1 [(15,0),(47,7)])
                (.tip 1 [])))
            (.tip 1 [(62,0)])
            (.tip 1 [(15,10),(47,3)])
            (.tip 1 []))
          (.cut 1 ⟨375940,595852,211916,0⟩
            (.tip 1 [(15,10),(47,6)])
            (.tip 1 [(15,0),(47,2)])
            (.cut 16 ⟨629210,887967,0,0⟩
              (.tip 1 [(15,9),(47,8)])
              (.tip 1 [(15,9),(47,4)])
              (.tip 1 [])
              (.tip 1 []))
            (.tip 1 []))
          (.tip 1 [])))
      (.cut 21 ⟨734081,0,0,696630⟩
        (.cut 9 ⟨197671,0,183591,829142⟩
          (.cut 22 ⟨0,0,625113,755099⟩
            (.tip 1 [])
            (.tip 1 [])
            (.tip 1 [(38,11)])
            (.tip 1 [(24,18),(38,11)]))
          (.tip 1 [])
          (.cut 17 ⟨630422,0,0,883081⟩
            (.tip 1 [(38,9)])
            (.tip 1 [])
            (.tip 1 [])
            (.tip 1 [(15,9),(47,2)]))
          (.cut 10 ⟨342670,0,318262,668040⟩
            (.cut 11 ⟨136158,0,632300,613213⟩
              (.tip 1 [(24,18),(38,11)])
              (.tip 1 [])
              (.tip 1 [(38,11),(24,7)])
              (.tip 1 [(62,0)]))
            (.tip 1 [])
            (.tip 1 [(15,10),(47,2)])
            (.tip 1 [(62,0)])))
        (.tip 1 [])
        (.tip 1 [])
        (.tip 1 [(62,0)]))
      (.tip 1 [])
      (.tip 1 []))
    (.tip 1 []))

private theorem check0102 :
    ProductTree.inspect rows ⟨62,47,62,38⟩ 121999000 ⟨999999,999999,999999,999999⟩ tree0102 = true := by
  decide +kernel

def excluded : List Quad := [⟨0,1,0,2⟩]

theorem impossible {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ r : ℕ, r.Prime ∧ 8 ≤ r ∧ r ∣ Nat.gcd (n.choose 8) (n.choose j))
    {pos : ℕ → ℕ} (ht : ∀ r, pos r < 8) (hd : ∀ r, top n 8 r ∣ n-pos r)
    (hw : Quad.pack pos ∈ excluded) : False := by
  obtain ⟨F,hF,hb,hv⟩ := Poly.witness hij hj
  have hl := numerical (M:=313) (E:=122) (C:=3628) hij hj hbad ht hd hF hb hv
    (by decide +kernel) (by decide) (by decide +kernel)
  have he : pos 2 = pos 5 := by
    simp only [excluded, List.mem_cons, List.not_mem_nil, or_false] at hw
    exact (congrArg Quad.a hw).trans (congrArg Quad.c hw).symm
  have hf := facts hij hj hbad ht hd (p:=2) (q:=5) (by decide) (by decide) (by decide) he
  have hu := levels_max (show 9 ≤ n by omega)
  simp only [excluded, List.mem_cons, List.not_mem_nil, or_false] at hw
  · have h := ProductTree.sound (valid hf) hu check0102
    rw [hw] at hl
    change 122000000 ≤ Quad.dot ⟨62,47,62,38⟩ (levels n) + 209 + 36 at hl
    clear * - h hl
    omega

end Erdos699.Peaks.Eight.Product0102
