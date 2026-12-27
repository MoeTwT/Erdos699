module

public import Erdos699.EightProductChoice
public import Erdos699.EightCross106
public import Erdos699.EightProduct0102Poly
public import Erdos699.EightProduct0221Part0
public import Erdos699.EightProduct0221Poly

/-!
# Excluding 0221 using two prime powers at one position
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Product0221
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

private theorem valid {n : ℕ} (hn : Facts n 3 5) :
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

private def tree0221 : ProductTree.Branch :=
  (.cut 0 ⟨750184,0,0,677548⟩
    (.cut 1 ⟨630422,0,0,883081⟩
      (.tip 1 [(14,2),(24,1)])
      (.tip 1 [])
      (.tip 1 [])
      (.cut 3 ⟨720582,0,0,829570⟩
        (.cut 4 ⟨709629,0,0,861175⟩
          (.cut 5 ⟨705125,0,0,874072⟩
            (.tip 1 [(14,2),(24,5)])
            (.tip 1 [])
            (.tip 1 [])
            (.tip 1 [(14,2),(24,5)]))
          (.tip 1 [])
          (.tip 1 [])
          (.cut 3 ⟨714008,0,0,836144⟩
            (.tip 1 [(14,2),(24,4)])
            (.tip 1 [])
            (.tip 1 [])
            (.tip 1 [(14,2),(24,3)])))
        (.tip 1 [])
        (.tip 1 [])
        (.cut 0 ⟨725721,0,0,702011⟩
          (.tip 1 [(14,2),(24,0)])
          (.tip 1 [])
          (.tip 1 [])
          (.tip 1 [(25,2),(71,0)]))))
    (.tip 1 [])
    (.tip 1 [])
    (.cut 6 ⟨866564,0,660559,0⟩
      (.tip 1 [(25,2),(71,7)])
      (.tip 1 [])
      (.cut 14 ⟨938723,550046,0,0⟩
        (.cut 9 ⟨851595,678748,0,0⟩
          (.tip 1 [(25,2),(71,7)])
          (.cut 10 ⟨860944,219890,322134,0⟩
            (.tip 1 [(25,2),(71,7)])
            (.tip 1 [(24,15),(38,11)])
            (.cut 12 ⟨886858,592089,0,0⟩
              (.cut 13 ⟨874925,0,0,662870⟩
                (.tip 1 [(51,7),(25,10)])
                (.tip 1 [])
                (.tip 1 [])
                (.tip 1 [(51,13),(25,10)]))
              (.cut 15 ⟨919076,0,0,651630⟩
                (.tip 1 [(71,15),(5,16)])
                (.tip 1 [])
                (.tip 1 [])
                (.tip 1 [(24,15),(38,16)]))
              (.tip 1 [])
              (.tip 1 []))
            (.tip 1 []))
          (.tip 1 [])
          (.tip 1 []))
        (.cut 10 ⟨860947,219890,322134,0⟩
          (.tip 1 [(25,2),(71,7)])
          (.cut 15 ⟨919699,0,0,651006⟩
            (.tip 1 [(24,15),(38,11)])
            (.tip 1 [])
            (.tip 1 [])
            (.tip 1 [(24,15),(38,11)]))
          (.cut 8 ⟨969125,499670,0,0⟩
            (.cut 16 ⟨939210,223291,280232,0⟩
              (.tip 1 [(24,15),(38,16)])
              (.tip 1 [(24,15),(38,16)])
              (.cut 15 ⟨919699,0,0,651006⟩
                (.tip 1 [(47,15)])
                (.tip 1 [])
                (.tip 1 [])
                (.tip 1 [(24,15),(38,14)]))
              (.tip 1 []))
            (.cut 16 ⟨939210,223291,280230,0⟩
              (.tip 1 [(24,15),(38,16)])
              (.tip 1 [(24,15),(38,16)])
              (.cut 15 ⟨919699,0,0,651006⟩
                (.tip 1 [(47,15)])
                (.tip 1 [])
                (.tip 1 [])
                (.tip 1 [(24,15),(38,8)]))
              (.tip 1 []))
            (.tip 1 [])
            (.tip 1 []))
          (.tip 1 []))
        (.tip 1 [])
        (.tip 1 []))
      (.tip 1 [])))

private def lower : List (Quad × ℕ) :=
  [(⟨48,14,14,24⟩,68999000), (⟨76,25,25,71⟩,138999000), (⟨62,38,38,47⟩,121999000)]

private theorem check0221 :
    ProductTree.inspectAny rows lower ⟨999999,999999,999999,999999⟩ tree0221 = true := by
  decide +kernel

def excluded : List Quad := [⟨0,2,2,1⟩]

theorem impossible {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ r : ℕ, r.Prime ∧ 8 ≤ r ∧ r ∣ Nat.gcd (n.choose 8) (n.choose j))
    {pos : ℕ → ℕ} (ht : ∀ r, pos r < 8) (hd : ∀ r, top n 8 r ∣ n-pos r)
    (hw : Quad.pack pos ∈ excluded) : False := by
  obtain ⟨F,hF,hb,hv⟩ := Poly.witness hij hj
  have hl := numerical (M:=202) (E:=69) (C:=2898) hij hj hbad ht hd hF hb hv
    (by decide +kernel) (by decide) (by decide +kernel)
  have he : pos 3 = pos 5 := by
    simp only [excluded, List.mem_cons, List.not_mem_nil, or_false] at hw
    exact (congrArg Quad.b hw).trans (congrArg Quad.c hw).symm
  have hf := facts hij hj hbad ht hd (p:=3) (q:=5) (by decide) (by decide) (by decide) he
  have hu := levels_max (show 9 ≤ n by omega)
  simp only [excluded, List.mem_cons, List.not_mem_nil, or_false] at hw
  obtain ⟨G,hG,hg,huG⟩ := P106.witness hij hj (large hij hj hbad)
  have hg' := numerical (M:=409) (E:=139) (C:=5020) hij hj hbad ht hd hG hg huG
    (by decide +kernel) (by decide) (by decide +kernel)
  obtain ⟨H,hH,hh,huH⟩ := Product0102.Poly.witness hij hj
  have hh' := numerical (M:=313) (E:=122) (C:=3628) hij hj hbad ht hd hH hh huH
    (by decide +kernel) (by decide) (by decide +kernel)
  rw [hw] at hl hg' hh'
  change 69000000 ≤ Quad.dot ⟨48,14,14,24⟩ (levels n) + 100 + 28 at hl
  change 139000000 ≤ Quad.dot ⟨76,25,25,71⟩ (levels n) + 197 + 50 at hg'
  change 122000000 ≤ Quad.dot ⟨62,38,38,47⟩ (levels n) + 185 + 36 at hh'
  apply ProductTree.soundAny (valid hf) hu check0221
  clear * - hl hg' hh'
  simp only [lower, List.forall_mem_cons, List.not_mem_nil, false_implies]
  exact ⟨by omega, by omega, by omega, fun _ => trivial⟩

end Erdos699.Peaks.Eight.Product0221
