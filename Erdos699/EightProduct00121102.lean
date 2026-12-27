module

public import Erdos699.EightProduct00121102Part0
public import Erdos699.EightProduct00121102Part1
public import Erdos699.EightProduct00121102Poly

/-!
# Excluding 0012 and 1102 using two prime powers at one position
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Product00121102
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
  Part1.cut22]

private theorem valid {n : ℕ} (hn : Facts n 2 3) :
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
    Part1.bound22 hn, fun _ => trivial⟩

private def tree0012 : ProductTree.Branch :=
  (.cut 22 ⟨0,0,625113,755099⟩
    (.tip 1 [])
    (.tip 1 [])
    (.cut 12 ⟨0,0,472244,895730⟩
      (.tip 1 [])
      (.tip 1 [])
      (.tip 1 [(30,12),(35,0)])
      (.cut 18 ⟨0,0,576607,830097⟩
        (.tip 1 [])
        (.tip 1 [])
        (.cut 13 ⟨0,0,532029,876082⟩
          (.tip 1 [])
          (.tip 1 [])
          (.tip 1 [(30,13),(35,0)])
          (.tip 1 [(30,13),(35,0)]))
        (.cut 20 ⟨734081,0,0,696630⟩
          (.cut 21 ⟨0,822613,565527,0⟩
            (.tip 1 [])
            (.cut 9 ⟨526557,208643,0,611375⟩
              (.cut 9 ⟨425616,208643,0,712332⟩
                (.cut 11 ⟨338325,612271,0,713475⟩
                  (.cut 10 ⟨194510,632250,0,599930⟩
                    (.cut 8 ⟨66727,740326,612936,0⟩
                      (.tip 1 [(34,8)])
                      (.tip 1 [(1,10),(34,8)])
                      (.tip 1 [(30,18),(35,0)])
                      (.tip 1 []))
                    (.tip 1 [(30,10)])
                    (.tip 1 [])
                    (.tip 1 [(35,0)]))
                  (.tip 1 [(5,0),(30,11)])
                  (.tip 1 [])
                  (.tip 1 [(35,0)]))
                (.tip 1 [(30,9)])
                (.tip 1 [])
                (.tip 1 [(35,0)]))
              (.tip 1 [(30,9)])
              (.tip 1 [])
              (.tip 1 [(35,0)]))
            (.tip 1 [(35,0)])
            (.tip 1 []))
          (.tip 1 [])
          (.tip 1 [])
          (.tip 1 [(35,0)]))))
    (.cut 14 ⟨0,0,818809,645025⟩
      (.tip 1 [])
      (.tip 1 [])
      (.cut 17 ⟨0,0,722367,723480⟩
        (.tip 1 [])
        (.tip 1 [])
        (.cut 21 ⟨0,822613,565527,0⟩
          (.tip 1 [])
          (.cut 20 ⟨734081,0,0,696630⟩
            (.cut 10 ⟨199452,632250,0,594996⟩
              (.tip 1 [(1,0),(34,8)])
              (.cut 9 ⟨526557,208643,0,611377⟩
                (.cut 11 ⟨386300,581677,0,696097⟩
                  (.cut 10 ⟨199452,627308,0,599930⟩
                    (.tip 1 [(30,10)])
                    (.cut 11 ⟨354794,595802,0,713475⟩
                      (.cut 11 ⟨339041,611555,0,713475⟩
                        (.cut 17 ⟨0,0,721576,724271⟩
                          (.tip 1 [])
                          (.tip 1 [])
                          (.tip 1 [(30,11)])
                          (.tip 1 [(30,17)]))
                        (.tip 1 [(30,11)])
                        (.tip 1 [])
                        (.tip 1 [(30,11)]))
                      (.tip 1 [(30,11)])
                      (.tip 1 [])
                      (.tip 1 [(5,0),(30,11)]))
                    (.tip 1 [])
                    (.tip 1 [(35,0)]))
                  (.cut 11 ⟨386300,564296,0,713475⟩
                    (.tip 1 [(30,11)])
                    (.cut 9 ⟨460225,208643,0,677712⟩
                      (.tip 1 [(1,9),(34,1)])
                      (.tip 1 [(30,9),(5,1)])
                      (.tip 1 [])
                      (.tip 1 [(35,0)]))
                    (.tip 1 [])
                    (.tip 1 [(35,0)]))
                  (.tip 1 [])
                  (.tip 1 [(35,0)]))
                (.tip 1 [(30,9),(5,1)])
                (.tip 1 [])
                (.tip 1 [(35,0)]))
              (.tip 1 [])
              (.tip 1 [(35,0)]))
            (.tip 1 [])
            (.tip 1 [])
            (.tip 1 [(35,0)]))
          (.tip 1 [(35,0)])
          (.tip 1 []))
        (.cut 21 ⟨0,822613,565527,0⟩
          (.tip 1 [])
          (.cut 15 ⟨759614,0,726307,0⟩
            (.cut 1 ⟨477523,252285,636997,0⟩
              (.cut 2 ⟨53490,593460,733078,0⟩
                (.tip 1 [(34,8)])
                (.cut 3 ⟨324361,512392,735356,0⟩
                  (.tip 1 [(34,7)])
                  (.tip 1 [(1,9),(34,1)])
                  (.tip 1 [(1,0),(34,1)])
                  (.tip 1 []))
                (.cut 10 ⟨199452,632250,0,594991⟩
                  (.tip 1 [(1,0),(34,8)])
                  (.cut 11 ⟨386300,596270,0,681503⟩
                    (.tip 1 [(5,0),(30,11)])
                    (.tip 1 [(1,0),(34,1)])
                    (.tip 1 [])
                    (.tip 1 [(35,0)]))
                  (.tip 1 [])
                  (.tip 1 [(35,0)]))
                (.tip 1 []))
              (.tip 1 [(1,9),(34,5)])
              (.tip 1 [(35,0)])
              (.tip 1 []))
            (.tip 1 [])
            (.cut 20 ⟨734081,0,0,696630⟩
              (.cut 10 ⟨199452,632250,0,594989⟩
                (.tip 1 [(1,0),(34,8)])
                (.cut 9 ⟨526557,208643,0,611377⟩
                  (.cut 1 ⟨458387,252285,656132,0⟩
                    (.cut 11 ⟨386300,596270,0,681503⟩
                      (.tip 1 [(5,0),(30,11)])
                      (.tip 1 [(1,0),(34,1)])
                      (.tip 1 [])
                      (.tip 1 [(35,0)]))
                    (.tip 1 [(30,9),(5,1)])
                    (.tip 1 [(35,0)])
                    (.tip 1 []))
                  (.tip 1 [(30,9),(5,1)])
                  (.tip 1 [])
                  (.tip 1 [(35,0)]))
                (.tip 1 [])
                (.tip 1 [(35,0)]))
              (.tip 1 [])
              (.tip 1 [])
              (.tip 1 [(35,0)]))
            (.tip 1 []))
          (.tip 1 [(35,0)])
          (.tip 1 [])))
      (.cut 19 ⟨0,0,906683,579545⟩
        (.tip 1 [])
        (.tip 1 [])
        (.cut 21 ⟨0,822613,565527,0⟩
          (.tip 1 [])
          (.cut 15 ⟨759614,0,726307,0⟩
            (.cut 1 ⟨477523,252285,636991,0⟩
              (.cut 2 ⟨53490,593460,733083,0⟩
                (.tip 1 [(34,8)])
                (.cut 3 ⟨324361,494603,753143,0⟩
                  (.cut 7 ⟨291581,549866,805540,0⟩
                    (.tip 1 [(34,2)])
                    (.tip 1 [(34,7)])
                    (.tip 1 [(34,7)])
                    (.tip 1 []))
                  (.tip 1 [(34,5)])
                  (.tip 1 [(1,0),(34,1)])
                  (.tip 1 []))
                (.tip 1 [(35,0)])
                (.tip 1 []))
              (.tip 1 [(1,9),(34,4)])
              (.tip 1 [(35,0)])
              (.tip 1 []))
            (.tip 1 [])
            (.tip 1 [(35,0)])
            (.tip 1 []))
          (.tip 1 [(35,0)])
          (.tip 1 []))
        (.cut 15 ⟨759094,0,726828,0⟩
          (.cut 21 ⟨0,822613,565527,0⟩
            (.tip 1 [])
            (.cut 1 ⟨441478,252285,673042,0⟩
              (.cut 2 ⟨53490,578176,748374,0⟩
                (.tip 1 [(34,8)])
                (.cut 16 ⟨0,537692,928477,0⟩
                  (.tip 1 [])
                  (.cut 6 ⟨347105,240786,902851,0⟩
                    (.tip 1 [(34,7)])
                    (.tip 1 [(34,6)])
                    (.tip 1 [(34,6)])
                    (.tip 1 []))
                  (.tip 1 [(1,0),(34,6)])
                  (.tip 1 []))
                (.tip 1 [(35,0)])
                (.tip 1 []))
              (.tip 1 [(1,0),(34,4)])
              (.tip 1 [(35,0)])
              (.tip 1 []))
            (.tip 1 [(35,0)])
            (.tip 1 []))
          (.tip 1 [])
          (.tip 1 [(35,0)])
          (.tip 1 [])))))

private theorem check0012 :
    ProductTree.inspect rows ⟨35,35,34,30⟩ 80999000 ⟨999999,999999,999999,999999⟩ tree0012 = true := by
  decide +kernel

private def tree1102 : ProductTree.Branch :=
  (.cut 22 ⟨0,0,625113,755099⟩
    (.tip 1 [])
    (.tip 1 [])
    (.cut 12 ⟨0,0,472244,895730⟩
      (.tip 1 [])
      (.tip 1 [])
      (.tip 1 [(30,12),(34,0)])
      (.cut 18 ⟨0,0,576607,830097⟩
        (.tip 1 [])
        (.tip 1 [])
        (.cut 13 ⟨0,0,532029,876082⟩
          (.tip 1 [])
          (.tip 1 [])
          (.tip 1 [(30,13),(34,0)])
          (.tip 1 [(30,13),(34,0)]))
        (.tip 1 [(30,18),(34,0)])))
    (.cut 14 ⟨0,0,818809,645023⟩
      (.tip 1 [])
      (.tip 1 [])
      (.cut 17 ⟨0,0,722367,723480⟩
        (.tip 1 [])
        (.tip 1 [])
        (.cut 21 ⟨0,822613,565527,0⟩
          (.tip 1 [])
          (.cut 20 ⟨734081,0,0,696630⟩
            (.cut 10 ⟨199452,632250,0,594993⟩
              (.tip 1 [(1,17),(34,8)])
              (.cut 9 ⟨526557,208643,0,611383⟩
                (.cut 11 ⟨386300,580887,0,696887⟩
                  (.cut 11 ⟨352324,598274,0,713475⟩
                    (.tip 1 [(30,11)])
                    (.tip 1 [(30,11)])
                    (.tip 1 [])
                    (.tip 1 [(4,0),(30,11)]))
                  (.cut 11 ⟨386300,564296,0,713475⟩
                    (.tip 1 [(30,11)])
                    (.tip 1 [(4,0),(30,9)])
                    (.tip 1 [])
                    (.tip 1 [(34,0)]))
                  (.tip 1 [])
                  (.tip 1 [(34,0)]))
                (.tip 1 [(30,9),(4,1)])
                (.tip 1 [])
                (.tip 1 [(34,0)]))
              (.tip 1 [])
              (.tip 1 [(34,0)]))
            (.tip 1 [])
            (.tip 1 [])
            (.tip 1 [(34,0)]))
          (.tip 1 [(34,0)])
          (.tip 1 []))
        (.cut 21 ⟨0,822613,565527,0⟩
          (.tip 1 [])
          (.cut 15 ⟨759614,0,726309,0⟩
            (.cut 1 ⟨477523,252285,636988,0⟩
              (.cut 2 ⟨53490,593460,733081,0⟩
                (.tip 1 [(1,14),(34,8)])
                (.cut 3 ⟨324361,510008,737741,0⟩
                  (.tip 1 [(1,14),(34,7)])
                  (.tip 1 [(1,14),(34,1)])
                  (.tip 1 [(1,17),(34,1)])
                  (.tip 1 []))
                (.cut 10 ⟨199452,632250,0,594990⟩
                  (.tip 1 [(1,17),(34,8)])
                  (.cut 11 ⟨386300,595708,0,682065⟩
                    (.tip 1 [(4,0),(30,11)])
                    (.tip 1 [(1,17),(34,1)])
                    (.tip 1 [])
                    (.tip 1 [(34,0)]))
                  (.tip 1 [])
                  (.tip 1 [(34,0)]))
                (.tip 1 []))
              (.tip 1 [(1,14),(34,5)])
              (.tip 1 [(34,0)])
              (.tip 1 []))
            (.tip 1 [])
            (.cut 20 ⟨734081,0,0,696630⟩
              (.cut 10 ⟨199452,632250,0,594996⟩
                (.tip 1 [(1,17),(34,8)])
                (.cut 9 ⟨526557,208643,0,611383⟩
                  (.cut 1 ⟨456378,252285,658135,0⟩
                    (.cut 11 ⟨386300,595707,0,682065⟩
                      (.tip 1 [(4,0),(30,11)])
                      (.tip 1 [(1,17),(34,1)])
                      (.tip 1 [])
                      (.tip 1 [(34,0)]))
                    (.tip 1 [(30,9),(4,1)])
                    (.tip 1 [(34,0)])
                    (.tip 1 []))
                  (.tip 1 [(30,9),(4,1)])
                  (.tip 1 [])
                  (.tip 1 [(34,0)]))
                (.tip 1 [])
                (.tip 1 [(34,0)]))
              (.tip 1 [])
              (.tip 1 [])
              (.tip 1 [(34,0)]))
            (.tip 1 []))
          (.tip 1 [(34,0)])
          (.tip 1 [])))
      (.cut 19 ⟨0,0,906683,579545⟩
        (.tip 1 [])
        (.tip 1 [])
        (.cut 15 ⟨759614,0,726307,0⟩
          (.cut 21 ⟨0,822613,565527,0⟩
            (.tip 1 [])
            (.cut 1 ⟨477523,252285,636996,0⟩
              (.cut 2 ⟨53490,593460,733081,0⟩
                (.tip 1 [(1,19),(34,8)])
                (.cut 7 ⟨346927,494520,805540,0⟩
                  (.cut 7 ⟨297459,543992,805540,0⟩
                    (.tip 1 [(1,19),(34,2)])
                    (.tip 1 [(1,19),(34,7)])
                    (.tip 1 [(34,7)])
                    (.tip 1 []))
                  (.tip 1 [(1,19),(34,5)])
                  (.tip 1 [(34,1)])
                  (.tip 1 []))
                (.tip 1 [(34,0)])
                (.tip 1 []))
              (.tip 1 [(1,19),(34,4)])
              (.tip 1 [(34,0)])
              (.tip 1 []))
            (.tip 1 [(34,0)])
            (.tip 1 []))
          (.tip 1 [])
          (.tip 1 [(34,0)])
          (.tip 1 []))
        (.cut 15 ⟨759093,0,726828,0⟩
          (.cut 21 ⟨0,822613,565527,0⟩
            (.tip 1 [])
            (.cut 1 ⟨432131,252285,682379,0⟩
              (.cut 2 ⟨53490,571401,755139,0⟩
                (.tip 1 [(1,19),(34,8)])
                (.cut 16 ⟨0,537692,928477,0⟩
                  (.tip 1 [])
                  (.cut 6 ⟨339723,240786,910232,0⟩
                    (.tip 1 [(1,19),(34,7)])
                    (.tip 1 [(1,19),(34,6)])
                    (.tip 1 [(1,19),(34,6)])
                    (.tip 1 []))
                  (.tip 1 [(1,19),(34,6)])
                  (.tip 1 []))
                (.tip 1 [(34,0)])
                (.tip 1 []))
              (.tip 1 [(1,19),(34,4)])
              (.tip 1 [(34,0)])
              (.tip 1 []))
            (.tip 1 [(34,0)])
            (.tip 1 []))
          (.tip 1 [])
          (.tip 1 [(34,0)])
          (.tip 1 [])))))

private theorem check1102 :
    ProductTree.inspect rows ⟨34,34,35,30⟩ 80999000 ⟨999999,999999,999999,999999⟩ tree1102 = true := by
  decide +kernel

def excluded : List Quad := [⟨0,0,1,2⟩, ⟨1,1,0,2⟩]

theorem impossible {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ r : ℕ, r.Prime ∧ 8 ≤ r ∧ r ∣ Nat.gcd (n.choose 8) (n.choose j))
    {pos : ℕ → ℕ} (ht : ∀ r, pos r < 8) (hd : ∀ r, top n 8 r ∣ n-pos r)
    (hw : Quad.pack pos ∈ excluded) : False := by
  obtain ⟨F,hF,hb,hv⟩ := Poly.witness hij hj
  have hl := numerical (M:=205) (E:=81) (C:=2100) hij hj hbad ht hd hF hb hv
    (by decide +kernel) (by decide) (by decide +kernel)
  have he : pos 2 = pos 3 := by
    simp only [excluded, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with hw|hw <;>
      exact (congrArg Quad.a hw).trans (congrArg Quad.b hw).symm
  have hf := facts hij hj hbad ht hd (p:=2) (q:=3) (by decide) (by decide) (by decide) he
  have hu := levels_max (show 9 ≤ n by omega)
  simp only [excluded, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with hw|hw
  · have h := ProductTree.sound (valid hf) hu check0012
    rw [hw] at hl
    change 81000000 ≤ Quad.dot ⟨35,35,34,30⟩ (levels n) + 134 + 21 at hl
    clear * - h hl
    omega
  · have h := ProductTree.sound (valid hf) hu check1102
    rw [hw] at hl
    change 81000000 ≤ Quad.dot ⟨34,34,35,30⟩ (levels n) + 133 + 21 at hl
    clear * - h hl
    omega

end Erdos699.Peaks.Eight.Product00121102
