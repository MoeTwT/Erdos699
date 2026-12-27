module

public import Erdos699.EightProduct2101Part0
public import Erdos699.EightProduct2101Poly

/-!
# Excluding 2101 using two prime powers at one position
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Product2101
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
  Part0.cut16]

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
    Part0.bound16 hn, fun _ => trivial⟩

private def tree2101 : ProductTree.Branch :=
  (.cut 9 ⟨729992,0,756036,0⟩
    (.cut 8 ⟨624918,0,894248,0⟩
      (.cut 11 ⟨545947,0,943730,0⟩
        (.cut 13 ⟨0,674809,755300,0⟩
          (.tip 1 [])
          (.cut 15 ⟨0,0,787613,682980⟩
            (.tip 1 [])
            (.tip 1 [])
            (.tip 1 [(48,0)])
            (.cut 4 ⟨0,260644,852423,230832⟩
              (.tip 1 [])
              (.cut 7 ⟨0,0,818809,645025⟩
                (.tip 1 [])
                (.tip 1 [])
                (.tip 1 [(48,7)])
                (.tip 1 [(48,4),(16,11)]))
              (.tip 1 [(48,0)])
              (.tip 1 [(48,4),(16,11)])))
          (.tip 1 [(48,0)])
          (.tip 1 []))
        (.tip 1 [])
        (.cut 13 ⟨0,676689,753419,0⟩
          (.tip 1 [])
          (.cut 16 ⟨0,0,625113,755099⟩
            (.tip 1 [])
            (.tip 1 [])
            (.tip 1 [(48,0)])
            (.cut 4 ⟨0,260644,852423,230832⟩
              (.tip 1 [])
              (.cut 7 ⟨0,0,818809,645023⟩
                (.tip 1 [])
                (.tip 1 [])
                (.tip 1 [(48,0)])
                (.tip 1 [(48,4),(16,8)]))
              (.tip 1 [(48,0)])
              (.tip 1 [(48,4),(16,8)])))
          (.tip 1 [(48,0)])
          (.tip 1 []))
        (.tip 1 []))
      (.tip 1 [])
      (.cut 16 ⟨0,0,625113,755099⟩
        (.tip 1 [])
        (.tip 1 [])
        (.tip 1 [(48,0)])
        (.cut 13 ⟨0,676689,753417,0⟩
          (.tip 1 [])
          (.cut 15 ⟨0,0,787613,682980⟩
            (.tip 1 [])
            (.tip 1 [])
            (.cut 1 ⟨603831,390628,0,345949⟩
              (.tip 1 [(48,0)])
              (.cut 3 ⟨689471,138124,0,715422⟩
                (.tip 1 [(48,0)])
                (.tip 1 [(47,3)])
                (.tip 1 [])
                (.tip 1 [(1,0),(47,1)]))
              (.tip 1 [])
              (.tip 1 [(1,0),(47,1)]))
            (.cut 5 ⟨0,327223,767305,289796⟩
              (.tip 1 [])
              (.cut 7 ⟨0,0,818809,645024⟩
                (.tip 1 [])
                (.tip 1 [])
                (.cut 7 ⟨0,0,812523,651309⟩
                  (.tip 1 [])
                  (.tip 1 [])
                  (.tip 1 [(1,5),(47,1)])
                  (.tip 1 [(1,5),(47,1)]))
                (.cut 4 ⟨0,260644,852422,230832⟩
                  (.tip 1 [])
                  (.cut 10 ⟨693688,0,858504,0⟩
                    (.tip 1 [(48,4),(16,8)])
                    (.tip 1 [])
                    (.tip 1 [(17,4),(47,10)])
                    (.tip 1 []))
                  (.cut 10 ⟨712567,0,839626,0⟩
                    (.tip 1 [(48,5),(16,10)])
                    (.tip 1 [])
                    (.tip 2 [(65,5),(63,10),(31,1)])
                    (.tip 1 []))
                  (.tip 1 [(48,4),(16,10)])))
              (.tip 1 [(48,0),(47,9)])
              (.cut 5 ⟨0,327223,829686,227418⟩
                (.tip 1 [])
                (.tip 1 [(48,5),(16,10)])
                (.tip 1 [(1,5),(47,1)])
                (.cut 10 ⟨693688,0,858504,0⟩
                  (.tip 1 [(48,4),(16,8)])
                  (.tip 1 [])
                  (.tip 1 [(17,4),(47,10)])
                  (.tip 1 [])))))
          (.tip 1 [(48,0)])
          (.tip 1 [])))
      (.tip 1 []))
    (.tip 1 [])
    (.cut 12 ⟨866564,0,660554,0⟩
      (.cut 6 ⟨672705,711560,0,0⟩
        (.tip 1 [(48,0)])
        (.cut 16 ⟨0,0,625113,755099⟩
          (.tip 1 [])
          (.tip 1 [])
          (.tip 1 [(48,0)])
          (.cut 1 ⟨603836,390628,0,345949⟩
            (.tip 1 [(48,0)])
            (.cut 3 ⟨746975,138124,0,657915⟩
              (.tip 1 [(48,0),(47,9)])
              (.tip 1 [(47,3)])
              (.tip 1 [])
              (.tip 1 [(1,0),(47,2)]))
            (.tip 1 [])
            (.tip 1 [(1,0),(47,2)])))
        (.tip 1 [])
        (.tip 1 []))
      (.tip 1 [])
      (.cut 6 ⟨673417,710850,0,0⟩
        (.tip 1 [(48,0)])
        (.cut 14 ⟨734081,0,0,696630⟩
          (.tip 1 [(48,0)])
          (.tip 1 [])
          (.tip 1 [])
          (.cut 1 ⟨639301,357665,0,343445⟩
            (.tip 1 [(48,0)])
            (.cut 2 ⟨857470,218104,0,401409⟩
              (.tip 1 [(1,0),(47,2)])
              (.tip 1 [(47,3)])
              (.tip 1 [])
              (.tip 1 [(47,2)]))
            (.tip 1 [])
            (.tip 1 [(1,0),(47,2)])))
        (.tip 1 [])
        (.tip 1 []))
      (.tip 1 []))
    (.tip 1 []))

private theorem check2101 :
    ProductTree.inspect rows ⟨47,48,64,48⟩ 131999000 ⟨999999,999999,999999,999999⟩ tree2101 = true := by
  decide +kernel

def excluded : List Quad := [⟨2,1,0,1⟩]

theorem impossible {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ r : ℕ, r.Prime ∧ 8 ≤ r ∧ r ∣ Nat.gcd (n.choose 8) (n.choose j))
    {pos : ℕ → ℕ} (ht : ∀ r, pos r < 8) (hd : ∀ r, top n 8 r ∣ n-pos r)
    (hw : Quad.pack pos ∈ excluded) : False := by
  obtain ⟨F,hF,hb,hv⟩ := Poly.witness hij hj
  have hl := numerical (M:=341) (E:=132) (C:=3766) hij hj hbad ht hd hF hb hv
    (by decide +kernel) (by decide) (by decide +kernel)
  have he : pos 3 = pos 7 := by
    simp only [excluded, List.mem_cons, List.not_mem_nil, or_false] at hw
    exact (congrArg Quad.b hw).trans (congrArg Quad.d hw).symm
  have hf := facts hij hj hbad ht hd (p:=3) (q:=7) (by decide) (by decide) (by decide) he
  have hu := levels_max (show 9 ≤ n by omega)
  simp only [excluded, List.mem_cons, List.not_mem_nil, or_false] at hw
  · have h := ProductTree.sound (valid hf) hu check2101
    rw [hw] at hl
    change 132000000 ≤ Quad.dot ⟨47,48,64,48⟩ (levels n) + 207 + 37 at hl
    clear * - h hl
    omega

end Erdos699.Peaks.Eight.Product2101
