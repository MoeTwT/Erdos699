module

public import Erdos699.EightProduct2021Part0
public import Erdos699.EightProduct2021Part1
public import Erdos699.EightProduct2021Poly

/-!
# Excluding 2021 using two prime powers at one position
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Product2021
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
  Part1.cut18]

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
    Part1.bound18 hn, fun _ => trivial⟩

private def tree2021 : ProductTree.Branch :=
  (.cut 17 ⟨0,890214,0,835254⟩
    (.tip 1 [])
    (.cut 9 ⟨725724,0,0,702011⟩
      (.cut 12 ⟨350116,0,325178,675627⟩
        (.cut 8 ⟨0,748770,627337,0⟩
          (.tip 1 [])
          (.cut 13 ⟨81879,0,380238,770766⟩
            (.cut 3 ⟨0,0,632300,764490⟩
              (.tip 1 [])
              (.tip 1 [])
              (.tip 1 [(3,8),(101,3)])
              (.tip 1 [(3,0),(101,3)]))
            (.tip 1 [])
            (.tip 1 [(101,12)])
            (.cut 3 ⟨136158,0,632300,613216⟩
              (.tip 1 [(3,0),(101,3)])
              (.tip 1 [])
              (.tip 1 [(3,8),(101,3)])
              (.tip 1 [(104,0)])))
          (.cut 13 ⟨81879,0,380238,770765⟩
            (.cut 18 ⟨0,874169,0,901392⟩
              (.tip 1 [])
              (.tip 1 [(3,8),(101,3)])
              (.tip 1 [])
              (.tip 1 [(3,10),(101,3)]))
            (.tip 1 [])
            (.cut 18 ⟨0,874169,0,901392⟩
              (.tip 1 [])
              (.tip 1 [(101,12),(3,1)])
              (.tip 1 [])
              (.tip 1 [(101,12),(3,1)]))
            (.cut 1 ⟨313097,859659,322760,0⟩
              (.tip 1 [(101,3),(3,1)])
              (.tip 1 [(101,3),(3,1)])
              (.tip 1 [(101,12),(3,1)])
              (.tip 1 [])))
          (.tip 1 []))
        (.tip 1 [])
        (.cut 7 ⟨628595,0,0,884909⟩
          (.cut 16 ⟨555290,0,0,943492⟩
            (.cut 18 ⟨0,874169,0,901392⟩
              (.tip 1 [])
              (.cut 12 ⟨350116,0,214483,786321⟩
                (.tip 1 [(101,12),(3,1)])
                (.tip 1 [])
                (.tip 1 [(22,18),(104,1)])
                (.tip 1 [(104,1)]))
              (.tip 1 [])
              (.tip 1 [(22,18),(104,1)]))
            (.tip 1 [])
            (.tip 1 [])
            (.cut 18 ⟨0,874169,0,901392⟩
              (.tip 1 [])
              (.cut 15 ⟨616511,0,0,905246⟩
                (.cut 14 ⟨613056,0,0,933084⟩
                  (.cut 1 ⟨500902,781597,213024,0⟩
                    (.tip 1 [(22,18),(104,1)])
                    (.tip 1 [(104,1)])
                    (.tip 1 [(22,18),(104,1)])
                    (.tip 1 []))
                  (.tip 1 [])
                  (.tip 1 [])
                  (.tip 1 [(22,18),(104,1)]))
                (.tip 1 [])
                (.tip 1 [])
                (.tip 1 [(22,18),(104,1)]))
              (.tip 1 [])
              (.tip 1 [(22,18),(104,1)])))
          (.tip 1 [])
          (.tip 1 [])
          (.cut 4 ⟨672706,711560,0,0⟩
            (.cut 6 ⟨645199,866454,0,0⟩
              (.tip 1 [(22,17),(104,1)])
              (.cut 1 ⟨542170,758710,194642,0⟩
                (.tip 1 [(104,1)])
                (.tip 1 [(104,2)])
                (.cut 7 ⟨630422,0,0,883081⟩
                  (.tip 1 [(104,1)])
                  (.tip 1 [])
                  (.tip 1 [])
                  (.tip 1 [(104,1)]))
                (.tip 1 []))
              (.tip 1 [])
              (.tip 1 []))
            (.tip 1 [(104,2)])
            (.tip 1 [])
            (.tip 1 [])))
        (.cut 8 ⟨0,748770,627337,0⟩
          (.tip 1 [])
          (.tip 1 [(104,0)])
          (.cut 2 ⟨462730,673140,364343,0⟩
            (.tip 1 [(104,1)])
            (.tip 1 [(104,0)])
            (.tip 1 [(104,1)])
            (.tip 1 []))
          (.tip 1 [])))
      (.tip 1 [])
      (.tip 1 [])
      (.cut 4 ⟨673417,710847,0,0⟩
        (.cut 8 ⟨0,748770,627337,0⟩
          (.tip 1 [])
          (.tip 1 [(104,0)])
          (.cut 2 ⟨432710,680869,386630,0⟩
            (.cut 3 ⟨136158,0,586034,659481⟩
              (.tip 1 [(3,10),(101,3)])
              (.tip 1 [])
              (.tip 1 [(104,1)])
              (.tip 1 [(104,1)]))
            (.tip 1 [(104,0)])
            (.tip 1 [(104,1)])
            (.tip 1 []))
          (.tip 1 []))
        (.tip 1 [(104,0)])
        (.tip 1 [])
        (.tip 1 [])))
    (.tip 1 [])
    (.cut 4 ⟨672708,711560,0,0⟩
      (.cut 10 ⟨0,889125,460789,0⟩
        (.tip 1 [])
        (.cut 8 ⟨0,748772,627337,0⟩
          (.tip 1 [])
          (.cut 13 ⟨81879,0,380238,770769⟩
            (.cut 3 ⟨0,0,632300,750150⟩
              (.tip 1 [])
              (.tip 1 [])
              (.tip 1 [(3,8),(101,3)])
              (.tip 1 [(3,0),(101,3)]))
            (.tip 1 [])
            (.tip 1 [(104,2)])
            (.cut 2 ⟨502732,608474,389007,0⟩
              (.cut 3 ⟨136158,0,632300,613210⟩
                (.tip 1 [(3,0),(101,3)])
                (.tip 1 [])
                (.tip 1 [(3,0),(101,3)])
                (.tip 1 [(104,0)]))
              (.tip 1 [(104,0)])
              (.tip 1 [(104,2)])
              (.tip 1 [])))
          (.cut 12 ⟨350116,0,325178,675628⟩
            (.cut 3 ⟨136158,0,520385,725125⟩
              (.tip 1 [(3,8),(101,3)])
              (.tip 1 [])
              (.tip 1 [(101,12),(3,1)])
              (.tip 1 [(101,3),(3,1)]))
            (.tip 1 [])
            (.tip 1 [(104,1)])
            (.cut 2 ⟨432353,680869,386982,0⟩
              (.tip 1 [(104,1)])
              (.tip 1 [(104,0)])
              (.tip 1 [(104,1)])
              (.tip 1 [])))
          (.tip 1 []))
        (.cut 12 ⟨350116,0,315329,685473⟩
          (.cut 13 ⟨81879,0,380238,770765⟩
            (.tip 1 [(101,11),(25,10)])
            (.tip 1 [])
            (.tip 1 [(101,12),(3,1)])
            (.cut 11 ⟨0,962734,0,692104⟩
              (.tip 1 [])
              (.tip 1 [(101,12),(3,1)])
              (.tip 1 [])
              (.tip 1 [(22,11),(104,1)])))
          (.tip 1 [])
          (.cut 5 ⟨569605,932531,0,0⟩
            (.tip 1 [(22,11),(104,1)])
            (.cut 6 ⟨645199,866454,0,0⟩
              (.tip 1 [(22,17),(104,1)])
              (.tip 1 [(104,1)])
              (.tip 1 [])
              (.tip 1 []))
            (.tip 1 [])
            (.tip 1 []))
          (.cut 1 ⟨446907,813625,234988,0⟩
            (.tip 1 [(22,11),(104,1)])
            (.tip 1 [(104,2)])
            (.tip 1 [(22,11),(104,1)])
            (.tip 1 [])))
        (.tip 1 []))
      (.cut 9 ⟨750184,0,0,677549⟩
        (.cut 13 ⟨81879,0,380238,770773⟩
          (.cut 3 ⟨0,0,632300,750150⟩
            (.tip 1 [])
            (.tip 1 [])
            (.tip 1 [(101,3)])
            (.tip 1 [(3,0),(101,3)]))
          (.tip 1 [])
          (.tip 1 [(104,2)])
          (.tip 1 [(104,0)]))
        (.tip 1 [])
        (.tip 1 [])
        (.tip 1 [(104,0)]))
      (.tip 1 [])
      (.tip 1 [])))

private theorem check2021 :
    ProductTree.inspect rows ⟨104,126,104,101⟩ 275999000 ⟨999999,999999,999999,999999⟩ tree2021 = true := by
  decide +kernel

def excluded : List Quad := [⟨2,0,2,1⟩]

theorem impossible {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ r : ℕ, r.Prime ∧ 8 ≤ r ∧ r ∣ Nat.gcd (n.choose 8) (n.choose j))
    {pos : ℕ → ℕ} (ht : ∀ r, pos r < 8) (hd : ∀ r, top n 8 r ∣ n-pos r)
    (hw : Quad.pack pos ∈ excluded) : False := by
  obtain ⟨F,hF,hb,hv⟩ := Poly.witness hij hj (large hij hj hbad)
  have hl := numerical (M:=739) (E:=276) (C:=10429) hij hj hbad ht hd hF hb hv
    (by decide +kernel) (by decide) (by decide +kernel)
  have he : pos 2 = pos 5 := by
    simp only [excluded, List.mem_cons, List.not_mem_nil, or_false] at hw
    exact (congrArg Quad.a hw).trans (congrArg Quad.c hw).symm
  have hf := facts hij hj hbad ht hd (p:=2) (q:=5) (by decide) (by decide) (by decide) he
  have hu := levels_max (show 9 ≤ n by omega)
  simp only [excluded, List.mem_cons, List.not_mem_nil, or_false] at hw
  · have h := ProductTree.sound (valid hf) hu check2021
    rw [hw] at hl
    change 276000000 ≤ Quad.dot ⟨104,126,104,101⟩ (levels n) + 435 + 104 at hl
    clear * - h hl
    omega

end Erdos699.Peaks.Eight.Product2021
