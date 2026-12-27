module

public import Erdos699.EightProduct1012Part0
public import Erdos699.EightProduct1012Part1
public import Erdos699.EightProduct1012Poly

/-!
# Excluding 1012 using two prime powers at one position
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Product1012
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
  Part1.cut19]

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
    Part1.bound19 hn, fun _ => trivial⟩

private def tree1012 : ProductTree.Branch :=
  (.cut 13 ⟨674406,710423,0,0⟩
    (.cut 10 ⟨0,702265,720683,0⟩
      (.tip 1 [])
      (.cut 6 ⟨83108,0,385942,767335⟩
        (.cut 7 ⟨0,0,632300,764490⟩
          (.tip 1 [])
          (.tip 1 [])
          (.tip 1 [(53,8)])
          (.tip 1 [(20,0),(53,7)]))
        (.tip 1 [])
        (.tip 1 [(73,5)])
        (.tip 1 [(73,0)]))
      (.cut 6 ⟨83108,0,385942,767333⟩
        (.cut 17 ⟨0,812005,597158,0⟩
          (.tip 1 [])
          (.tip 1 [(20,17),(53,8)])
          (.cut 19 ⟨0,931803,0,902036⟩
            (.tip 1 [])
            (.tip 1 [(20,17),(53,8)])
            (.tip 1 [])
            (.cut 19 ⟨0,971981,0,861858⟩
              (.tip 1 [])
              (.tip 1 [(20,17),(53,7)])
              (.tip 1 [])
              (.tip 1 [(20,17),(53,7)])))
          (.tip 1 []))
        (.tip 1 [])
        (.cut 11 ⟨569605,932531,0,0⟩
          (.cut 18 ⟨0,885284,0,904456⟩
            (.tip 1 [])
            (.cut 8 ⟨85017,0,335874,931039⟩
              (.tip 1 [(53,8)])
              (.tip 1 [])
              (.tip 1 [(3,18),(73,4)])
              (.tip 1 [(3,18),(73,4)]))
            (.tip 1 [])
            (.cut 3 ⟨397681,834863,214018,0⟩
              (.tip 1 [(3,19),(73,3)])
              (.tip 1 [(73,4)])
              (.cut 19 ⟨0,970987,0,862852⟩
                (.tip 1 [])
                (.tip 1 [(3,19),(73,2)])
                (.tip 1 [])
                (.tip 1 [(3,19),(73,3)]))
              (.tip 1 [])))
          (.cut 5 ⟨553901,680869,265437,0⟩
            (.cut 8 ⟨85017,0,335869,931031⟩
              (.tip 1 [(53,8)])
              (.tip 1 [])
              (.cut 18 ⟨0,880268,0,909471⟩
                (.tip 1 [])
                (.tip 1 [(3,18),(73,4)])
                (.tip 1 [])
                (.tip 1 [(3,18),(73,2)]))
              (.cut 18 ⟨0,885284,0,904455⟩
                (.tip 1 [])
                (.tip 1 [(3,18),(73,4)])
                (.tip 1 [])
                (.tip 1 [(3,19),(73,2)])))
            (.tip 1 [(73,5)])
            (.cut 15 ⟨628595,0,0,884909⟩
              (.cut 18 ⟨0,880268,0,909471⟩
                (.tip 1 [])
                (.cut 9 ⟨560085,0,0,967334⟩
                  (.tip 1 [(3,18),(73,4)])
                  (.tip 1 [])
                  (.tip 1 [])
                  (.cut 14 ⟨612128,0,0,944652⟩
                    (.tip 1 [(3,18),(73,4)])
                    (.tip 1 [])
                    (.tip 1 [])
                    (.tip 1 [(3,18),(73,4)])))
                (.tip 1 [])
                (.tip 1 [(3,18),(73,2)]))
              (.tip 1 [])
              (.tip 1 [])
              (.cut 12 ⟨629008,888453,0,0⟩
                (.tip 1 [(73,2)])
                (.tip 1 [(73,4)])
                (.tip 1 [])
                (.tip 1 [])))
            (.tip 1 []))
          (.tip 1 [])
          (.tip 1 []))
        (.cut 1 ⟨224398,711326,473599,0⟩
          (.cut 17 ⟨0,812005,597158,0⟩
            (.tip 1 [])
            (.tip 1 [(53,7),(20,1)])
            (.cut 1 ⟨176963,711326,521037,0⟩
              (.tip 1 [(53,7),(20,1)])
              (.tip 1 [(53,7),(20,1)])
              (.tip 1 [(73,1)])
              (.tip 1 []))
            (.tip 1 []))
          (.tip 1 [(73,0)])
          (.cut 3 ⟨411925,795512,239115,0⟩
            (.tip 1 [(73,3)])
            (.tip 1 [(73,5)])
            (.cut 11 ⟨569605,932531,0,0⟩
              (.tip 1 [(73,3)])
              (.tip 1 [(73,2)])
              (.tip 1 [])
              (.tip 1 []))
            (.tip 1 []))
          (.tip 1 [])))
      (.tip 1 []))
    (.cut 16 ⟨750184,0,0,677549⟩
      (.cut 6 ⟨83108,0,385942,767324⟩
        (.cut 7 ⟨0,0,632300,764490⟩
          (.tip 1 [])
          (.tip 1 [])
          (.tip 1 [(53,8)])
          (.tip 1 [(20,0),(53,7)]))
        (.tip 1 [])
        (.cut 15 ⟨630422,0,0,883083⟩
          (.tip 1 [(73,5)])
          (.tip 1 [])
          (.tip 1 [])
          (.tip 1 [(73,5)]))
        (.tip 1 [(73,0)]))
      (.tip 1 [])
      (.tip 1 [])
      (.tip 1 [(73,0)]))
    (.tip 1 [])
    (.tip 1 []))

private theorem check1012 :
    ProductTree.inspect rows ⟨73,76,73,53⟩ 167999000 ⟨999999,999999,999999,999999⟩ tree1012 = true := by
  decide +kernel

def excluded : List Quad := [⟨1,0,1,2⟩]

theorem impossible {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ r : ℕ, r.Prime ∧ 8 ≤ r ∧ r ∣ Nat.gcd (n.choose 8) (n.choose j))
    {pos : ℕ → ℕ} (ht : ∀ r, pos r < 8) (hd : ∀ r, top n 8 r ∣ n-pos r)
    (hw : Quad.pack pos ∈ excluded) : False := by
  obtain ⟨F,hF,hb,hv⟩ := Poly.witness hij hj
  have hl := numerical (M:=441) (E:=168) (C:=5124) hij hj hbad ht hd hF hb hv
    (by decide +kernel) (by decide) (by decide +kernel)
  have he : pos 2 = pos 5 := by
    simp only [excluded, List.mem_cons, List.not_mem_nil, or_false] at hw
    exact (congrArg Quad.a hw).trans (congrArg Quad.c hw).symm
  have hf := facts hij hj hbad ht hd (p:=2) (q:=5) (by decide) (by decide) (by decide) he
  have hu := levels_max (show 9 ≤ n by omega)
  simp only [excluded, List.mem_cons, List.not_mem_nil, or_false] at hw
  · have h := ProductTree.sound (valid hf) hu check1012
    rw [hw] at hl
    change 168000000 ≤ Quad.dot ⟨73,76,73,53⟩ (levels n) + 275 + 51 at hl
    clear * - h hl
    omega

end Erdos699.Peaks.Eight.Product1012
