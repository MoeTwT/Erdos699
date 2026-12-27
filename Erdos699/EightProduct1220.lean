module

public import Erdos699.EightAPEvenGainRows
public import Erdos699.EightProduct1220Part0
public import Erdos699.EightProduct1220Poly

/-!
# Excluding 1220 using two prime powers at one position
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Product1220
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
  Part0.cut15,
  EvenGainRows.cut88,
  EvenGainRows.cut39]

private theorem valid {n : ℕ} (hn : Facts n 3 5)
    (hap16 : EvenGainRows.cut88.holds (levels n))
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
    Part0.bound15 hn,
    hap16,
    hap17, fun _ => trivial⟩

private def tree1220 : ProductTree.Branch :=
  (.cut 8 ⟨730314,0,0,697425⟩
    (.cut 5 ⟨628594,0,0,884909⟩
      (.cut 15 ⟨555290,0,0,943492⟩
        (.tip 1 [(31,0),(41,7)])
        (.tip 1 [])
        (.tip 1 [])
        (.cut 14 ⟨616511,0,0,905246⟩
          (.cut 13 ⟨0,0,632300,749367⟩
            (.tip 1 [])
            (.tip 1 [])
            (.cut 12 ⟨0,0,463510,889549⟩
              (.tip 1 [])
              (.tip 1 [])
              (.cut 17 ⟨549250,543070,0,480955⟩
                (.tip 1 [(31,0)])
                (.cut 11 ⟨0,0,424946,923366⟩
                  (.tip 1 [])
                  (.tip 1 [])
                  (.tip 1 [(10,11),(31,17)])
                  (.tip 1 [(10,12),(31,17)]))
                (.tip 1 [])
                (.tip 1 [(31,0)]))
              (.tip 1 [(31,0)]))
            (.tip 1 [(31,0)]))
          (.tip 1 [])
          (.tip 1 [])
          (.tip 1 [(31,0),(41,14)])))
      (.tip 1 [])
      (.tip 1 [])
      (.cut 13 ⟨0,0,632300,749367⟩
        (.tip 1 [])
        (.tip 1 [])
        (.cut 17 ⟨549254,543070,0,480955⟩
          (.tip 1 [(31,0)])
          (.cut 1 ⟨662515,293470,429926,0⟩
            (.cut 2 ⟨623567,312501,457806,0⟩
              (.tip 1 [(31,0)])
              (.tip 1 [(31,13),(10,5)])
              (.tip 1 [(10,5),(31,16)])
              (.tip 1 []))
            (.tip 1 [(15,8),(31,1)])
            (.cut 16 ⟨658367,506225,0,516429⟩
              (.tip 1 [(10,5),(31,16)])
              (.tip 1 [(15,8),(31,1)])
              (.tip 1 [])
              (.tip 1 [(31,1)]))
            (.tip 1 []))
          (.tip 1 [])
          (.tip 1 [(31,0)]))
        (.tip 1 [(31,0),(41,8)])))
    (.tip 1 [])
    (.tip 1 [])
    (.cut 8 ⟨750184,0,0,677549⟩
      (.tip 1 [(31,0),(41,8)])
      (.tip 1 [])
      (.tip 1 [])
      (.cut 6 ⟨805211,0,709839,0⟩
        (.tip 1 [(31,0),(41,8)])
        (.tip 1 [])
        (.cut 17 ⟨571065,543070,0,459144⟩
          (.tip 1 [(31,0)])
          (.cut 1 ⟨740637,239257,406026,0⟩
            (.tip 1 [(31,0)])
            (.cut 9 ⟨950955,0,0,634990⟩
              (.cut 9 ⟨930899,0,0,655047⟩
                (.tip 1 [(15,9),(31,4)])
                (.tip 1 [])
                (.tip 1 [])
                (.tip 1 [(15,9),(31,4)]))
              (.tip 1 [])
              (.tip 1 [])
              (.tip 1 [(15,10),(31,3)]))
            (.cut 9 ⟨950955,0,0,634990⟩
              (.cut 9 ⟨930899,0,0,655047⟩
                (.tip 1 [(15,9),(31,4)])
                (.tip 1 [])
                (.tip 1 [])
                (.tip 1 [(15,9),(31,4)]))
              (.tip 1 [])
              (.tip 1 [])
              (.cut 16 ⟨658367,506230,0,516429⟩
                (.tip 1 [(31,16)])
                (.tip 1 [(15,10),(31,3)])
                (.tip 1 [])
                (.tip 1 [(31,3)])))
            (.tip 1 []))
          (.tip 1 [])
          (.tip 1 [(31,0)]))
        (.tip 1 []))))

private theorem check1220 :
    ProductTree.inspect rows ⟨46,31,31,41⟩ 96999000 ⟨999999,999999,999999,999999⟩ tree1220 = true := by
  decide +kernel

def excluded : List Quad := [⟨1,2,2,0⟩]

theorem impossible {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ r : ℕ, r.Prime ∧ 8 ≤ r ∧ r ∣ Nat.gcd (n.choose 8) (n.choose j))
    {pos : ℕ → ℕ} (ht : ∀ r, pos r < 8) (hd : ∀ r, top n 8 r ∣ n-pos r)
    (hw : Quad.pack pos ∈ excluded) : False := by
  obtain ⟨F,hF,hb,hv⟩ := Poly.witness hij hj
  have hl := numerical (M:=265) (E:=97) (C:=3088) hij hj hbad ht hd hF hb hv
    (by decide +kernel) (by decide) (by decide +kernel)
  have he : pos 3 = pos 5 := by
    simp only [excluded, List.mem_cons, List.not_mem_nil, or_false] at hw
    exact (congrArg Quad.b hw).trans (congrArg Quad.c hw).symm
  have hf := facts hij hj hbad ht hd (p:=3) (q:=5) (by decide) (by decide) (by decide) he
  have hu := levels_max (show 9 ≤ n by omega)
  simp only [excluded, List.mem_cons, List.not_mem_nil, or_false] at hw
  have ha : pos 2 = 1 := congrArg Quad.a hw
  have hb3 : pos 3 = 2 := congrArg Quad.b hw
  have hd7 : pos 7 = 0 := congrArg Quad.d hw
  have hmid : pos 3 + pos 7 = 2 * pos 2 := by omega
  have hne : pos 3 ≠ pos 7 := by omega
  have hap16 := EvenGainRows.bound88 hij hj hbad (ht 2) (ht 3) (ht 7)
    (hd 2) (hd 3) (hd 7) hmid hne
  have hap17 := EvenGainRows.bound39 hij hj hbad (ht 2) (ht 3) (ht 7)
    (hd 2) (hd 3) (hd 7) hmid hne
  · have h := ProductTree.sound (valid hf hap16 hap17) hu check1220
    rw [hw] at hl
    change 97000000 ≤ Quad.dot ⟨46,31,31,41⟩ (levels n) + 149 + 30 at hl
    clear * - h hl
    omega

end Erdos699.Peaks.Eight.Product1220
