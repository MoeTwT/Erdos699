module

public import Erdos699.EightAPEvenGainRows
public import Erdos699.EightProduct1002Part0
public import Erdos699.EightProduct1002Poly

/-!
# Excluding 1002 using two prime powers at one position
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Product1002
open Slots Nine Nine.Combine Fourteen ProductBound

set_option exponentiation.threshold 1000000000
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000

private def rows : List Nine.Combine.Row := [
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
  EvenGainRows.cut88,
  EvenGainRows.cut148,
  EvenGainRows.cut39]

private theorem valid {n : ℕ} (hn : Facts n 3 5)
    (hap15 : EvenGainRows.cut88.holds (levels n))
    (hap16 : EvenGainRows.cut148.holds (levels n))
    (hap17 : EvenGainRows.cut39.holds (levels n)) :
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
    hap15,
    hap16,
    hap17, fun _ => trivial⟩

private def tree1002 : ProductTree.Branch :=
  (.cut 5 ⟨750184,0,0,677551⟩
    (.cut 2 ⟨630422,0,0,883082⟩
      (.cut 14 ⟨555290,0,0,943492⟩
        (.cut 9 ⟨0,0,632300,749367⟩
          (.tip 1 [])
          (.tip 1 [])
          (.cut 8 ⟨0,0,463510,889548⟩
            (.tip 1 [])
            (.tip 1 [])
            (.cut 7 ⟨0,0,441831,916553⟩
              (.tip 1 [])
              (.tip 1 [])
              (.cut 17 ⟨549254,543070,0,480955⟩
                (.tip 1 [(82,0)])
                (.tip 1 [(66,17)])
                (.tip 1 [])
                (.tip 1 [(82,0)]))
              (.tip 1 [(82,0)]))
            (.tip 1 [(82,0)]))
          (.tip 1 [(82,0)]))
        (.tip 1 [])
        (.tip 1 [])
        (.cut 13 ⟨616511,0,0,905246⟩
          (.cut 9 ⟨0,0,632300,749371⟩
            (.tip 1 [])
            (.tip 1 [])
            (.cut 8 ⟨0,0,463510,889550⟩
              (.tip 1 [])
              (.tip 1 [])
              (.cut 17 ⟨549251,543070,0,480955⟩
                (.tip 1 [(82,0)])
                (.cut 7 ⟨0,0,441831,916553⟩
                  (.tip 1 [])
                  (.tip 1 [])
                  (.tip 1 [(66,17)])
                  (.tip 1 [(16,0),(66,17)]))
                (.tip 1 [])
                (.tip 1 [(82,0)]))
              (.tip 1 [(82,0)]))
            (.tip 1 [(82,0)]))
          (.tip 1 [])
          (.tip 1 [])
          (.cut 9 ⟨0,0,632300,749371⟩
            (.tip 1 [])
            (.tip 1 [])
            (.cut 2 ⟨628594,0,0,884909⟩
              (.cut 17 ⟨549254,543070,0,480955⟩
                (.tip 1 [(82,0)])
                (.cut 8 ⟨0,0,463510,889549⟩
                  (.tip 1 [])
                  (.tip 1 [])
                  (.tip 1 [(16,0),(66,17)])
                  (.tip 1 [(82,0),(66,2)]))
                (.tip 1 [])
                (.tip 1 [(82,0)]))
              (.tip 1 [])
              (.tip 1 [])
              (.tip 1 [(82,0),(66,2)]))
            (.tip 1 [(82,0)]))))
      (.tip 1 [])
      (.tip 1 [])
      (.cut 5 ⟨725721,0,0,702011⟩
        (.cut 9 ⟨0,0,632300,749373⟩
          (.tip 1 [])
          (.tip 1 [])
          (.cut 17 ⟨549252,543070,0,480955⟩
            (.tip 1 [(82,0)])
            (.cut 10 ⟨664197,292010,427787,0⟩
              (.cut 1 ⟨623568,312501,457806,0⟩
                (.tip 1 [(82,0)])
                (.tip 1 [(66,9),(16,1)])
                (.cut 15 ⟨643972,520625,0,516429⟩
                  (.tip 1 [(66,15),(16,1)])
                  (.tip 1 [(66,15),(16,1)])
                  (.tip 1 [])
                  (.tip 1 [(66,15),(16,1)]))
                (.tip 1 []))
              (.tip 1 [(9,2),(82,10)])
              (.cut 15 ⟨658367,506228,0,516429⟩
                (.tip 1 [(66,15)])
                (.tip 1 [(9,2),(82,10)])
                (.tip 1 [])
                (.tip 1 [(82,10)]))
              (.tip 1 []))
            (.tip 1 [])
            (.tip 1 [(82,0)]))
          (.tip 1 [(82,0),(66,5)]))
        (.tip 1 [])
        (.tip 1 [])
        (.tip 1 [(82,0),(66,5)])))
    (.tip 1 [])
    (.tip 1 [])
    (.cut 4 ⟨759002,0,727107,0⟩
      (.tip 1 [(82,0),(66,5)])
      (.tip 1 [])
      (.cut 15 ⟨658367,583125,0,439537⟩
        (.tip 1 [(82,0)])
        (.cut 10 ⟨712306,263855,407837,0⟩
          (.tip 1 [(82,0)])
          (.cut 3 ⟨881339,0,650011,0⟩
            (.cut 4 ⟨759906,0,726202,0⟩
              (.tip 1 [(9,5),(82,10)])
              (.tip 1 [])
              (.cut 3 ⟨873577,0,657773,0⟩
                (.tip 1 [(9,5),(82,11)])
                (.tip 1 [])
                (.tip 1 [(9,5),(82,11)])
                (.tip 1 []))
              (.tip 1 []))
            (.tip 1 [])
            (.cut 11 ⟨881438,165227,511659,0⟩
              (.tip 1 [(9,5),(82,11)])
              (.cut 6 ⟨965186,0,0,629550⟩
                (.tip 1 [(66,6),(25,11)])
                (.tip 1 [])
                (.tip 1 [])
                (.tip 1 [(9,6),(82,12)]))
              (.tip 1 [(9,6),(82,12)])
              (.tip 1 []))
            (.tip 1 []))
          (.cut 16 ⟨895522,467565,0,533976⟩
            (.tip 1 [(66,16),(16,11)])
            (.tip 1 [(9,6),(82,12)])
            (.tip 1 [])
            (.cut 11 ⟨881438,349261,327625,0⟩
              (.tip 1 [(66,16),(16,11)])
              (.tip 1 [(82,12)])
              (.tip 1 [(66,16),(16,12)])
              (.tip 1 [])))
          (.tip 1 []))
        (.tip 1 [])
        (.cut 3 ⟨881339,0,650011,0⟩
          (.tip 1 [(82,0)])
          (.tip 1 [])
          (.cut 10 ⟨735505,292010,356487,0⟩
            (.tip 1 [(82,0)])
            (.tip 1 [(82,11)])
            (.cut 16 ⟨895522,638716,0,362827⟩
              (.tip 1 [(82,0)])
              (.tip 1 [(82,12)])
              (.tip 1 [])
              (.tip 1 [(82,0)]))
            (.tip 1 []))
          (.tip 1 [])))
      (.tip 1 [])))

private theorem check1002 :
    ProductTree.inspect rows ⟨91,82,82,66⟩ 197999000 ⟨999999,999999,999999,999999⟩ tree1002 = true := by
  decide +kernel

def excluded : List Quad := [⟨1,0,0,2⟩]

theorem impossible {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ r : ℕ, r.Prime ∧ 8 ≤ r ∧ r ∣ Nat.gcd (n.choose 8) (n.choose j))
    {pos : ℕ → ℕ} (ht : ∀ r, pos r < 8) (hd : ∀ r, top n 8 r ∣ n-pos r)
    (hw : Quad.pack pos ∈ excluded) : False := by
  obtain ⟨F,hF,hb,hv⟩ := Poly.witness hij hj
  have hl := numerical (M:=530) (E:=198) (C:=6621) hij hj hbad ht hd hF hb hv
    (by decide +kernel) (by decide) (by decide +kernel)
  have he : pos 3 = pos 5 := by
    simp only [excluded, List.mem_cons, List.not_mem_nil, or_false] at hw
    exact (congrArg Quad.b hw).trans (congrArg Quad.c hw).symm
  have hf := facts hij hj hbad ht hd (p:=3) (q:=5) (by decide) (by decide) (by decide) he
  have hu := levels_max (show 9 ≤ n by omega)
  simp only [excluded, List.mem_cons, List.not_mem_nil, or_false] at hw
  have ha : pos 2 = 1 := congrArg Quad.a hw
  have hb3 : pos 3 = 0 := congrArg Quad.b hw
  have hd7 : pos 7 = 2 := congrArg Quad.d hw
  have hmid : pos 3 + pos 7 = 2 * pos 2 := by omega
  have hne : pos 3 ≠ pos 7 := by omega
  have hap15 := EvenGainRows.bound88 hij hj hbad (ht 2) (ht 3) (ht 7)
    (hd 2) (hd 3) (hd 7) hmid hne
  have hap16 := EvenGainRows.bound148 hij hj hbad (ht 2) (ht 3) (ht 7)
    (hd 2) (hd 3) (hd 7) hmid hne
  have hap17 := EvenGainRows.bound39 hij hj hbad (ht 2) (ht 3) (ht 7)
    (hd 2) (hd 3) (hd 7) hmid hne
  · have h := ProductTree.sound (valid hf hap15 hap16 hap17) hu check1002
    rw [hw] at hl
    change 198000000 ≤ Quad.dot ⟨91,82,82,66⟩ (levels n) + 321 + 66 at hl
    clear * - h hl
    omega

end Erdos699.Peaks.Eight.Product1002
