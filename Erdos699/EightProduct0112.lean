module

public import Erdos699.EightAPFifteenRows
public import Erdos699.EightProduct0112Part0
public import Erdos699.EightProduct0112Poly

/-!
# Excluding 0112 using two prime powers at one position
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Product0112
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
  FifteenRows.cut2329]

private theorem valid {n : ℕ} (hn : Facts n 3 5)
    (hap : FifteenRows.cut2329.holds (levels n)) :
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
    hap, fun _ => trivial⟩

private def tree0112 : ProductTree.Branch :=
  (.cut 10 ⟨735475,0,0,683869⟩
    (.cut 2 ⟨630422,0,0,883083⟩
      (.tip 1 [(53,0),(51,9)])
      (.tip 1 [])
      (.tip 1 [])
      (.cut 13 ⟨0,0,632300,749371⟩
        (.tip 1 [])
        (.tip 1 [])
        (.cut 4 ⟨672223,712606,0,0⟩
          (.tip 1 [(53,0),(51,2)])
          (.cut 14 ⟨562434,227292,332978,611646⟩
            (.tip 1 [(53,0)])
            (.tip 1 [(51,14)])
            (.cut 10 ⟨731098,0,0,688246⟩
              (.cut 14 ⟨659817,227292,225383,621859⟩
                (.tip 1 [(2,0),(51,14)])
                (.tip 1 [(51,14)])
                (.tip 1 [(2,4),(51,14)])
                (.tip 1 [(2,0),(51,14)]))
              (.tip 1 [])
              (.tip 1 [])
              (.tip 1 [(2,0),(51,14)]))
            (.tip 1 [(53,0)]))
          (.tip 1 [])
          (.tip 1 []))
        (.tip 1 [(53,0),(51,10)])))
    (.tip 1 [])
    (.tip 1 [])
    (.cut 8 ⟨807529,0,709477,0⟩
      (.tip 1 [(53,0),(51,10)])
      (.tip 1 [])
      (.cut 4 ⟨674406,710427,0,0⟩
        (.tip 1 [(53,0)])
        (.cut 1 ⟨856078,227587,333409,0⟩
          (.cut 14 ⟨664532,227292,332978,509554⟩
            (.tip 1 [(53,0)])
            (.tip 1 [(2,8),(51,14)])
            (.tip 1 [(2,0),(51,14)])
            (.tip 1 [(53,0)]))
          (.cut 3 ⟨920519,0,600964,0⟩
            (.tip 1 [(2,1),(51,14)])
            (.tip 1 [])
            (.tip 1 [(2,1),(51,14)])
            (.tip 1 []))
          (.cut 6 ⟨886858,592089,0,0⟩
            (.cut 5 ⟨856485,673858,0,0⟩
              (.tip 1 [(2,0),(51,14)])
              (.cut 11 ⟨874925,0,0,662870⟩
                (.tip 1 [(2,1),(51,14)])
                (.tip 1 [])
                (.tip 1 [])
                (.tip 1 [(2,1),(51,14)]))
              (.tip 1 [])
              (.tip 1 []))
            (.cut 7 ⟨965685,498467,0,0⟩
              (.cut 12 ⟨944344,0,0,650392⟩
                (.cut 11 ⟨878363,0,0,659432⟩
                  (.tip 1 [(2,1),(51,14)])
                  (.tip 1 [])
                  (.tip 1 [])
                  (.tip 1 [(2,1),(51,14)]))
                (.tip 1 [])
                (.tip 1 [])
                (.cut 12 ⟨957376,0,0,637359⟩
                  (.tip 1 [(2,1),(51,14)])
                  (.tip 1 [])
                  (.tip 1 [])
                  (.tip 1 [(2,1),(51,14)])))
              (.cut 12 ⟨965220,0,0,629516⟩
                (.tip 1 [(2,1),(51,14)])
                (.tip 1 [])
                (.tip 1 [])
                (.tip 1 [(2,1),(51,14)]))
              (.tip 1 [])
              (.tip 1 []))
            (.tip 1 [])
            (.tip 1 []))
          (.tip 1 []))
        (.tip 1 [])
        (.tip 1 []))
      (.tip 1 [])))

private theorem check0112 :
    ProductTree.inspect rows ⟨80,53,53,51⟩ 152999000 ⟨999999,999999,999999,999999⟩ tree0112 = true := by
  decide +kernel

def excluded : List Quad := [⟨0,1,1,2⟩]

theorem impossible {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ r : ℕ, r.Prime ∧ 8 ≤ r ∧ r ∣ Nat.gcd (n.choose 8) (n.choose j))
    {pos : ℕ → ℕ} (ht : ∀ r, pos r < 8) (hd : ∀ r, top n 8 r ∣ n-pos r)
    (hw : Quad.pack pos ∈ excluded) : False := by
  obtain ⟨F,hF,hb,hv⟩ := Poly.witness hij hj (large hij hj hbad)
  have hl := numerical (M:=403) (E:=153) (C:=5700) hij hj hbad ht hd hF hb hv
    (by decide +kernel) (by decide) (by decide +kernel)
  have he : pos 3 = pos 5 := by
    simp only [excluded, List.mem_cons, List.not_mem_nil, or_false] at hw
    exact (congrArg Quad.b hw).trans (congrArg Quad.c hw).symm
  have hf := facts hij hj hbad ht hd (p:=3) (q:=5) (by decide) (by decide) (by decide) he
  have hu := levels_max (show 9 ≤ n by omega)
  simp only [excluded, List.mem_cons, List.not_mem_nil, or_false] at hw
  have ha : pos 2 = 0 := congrArg Quad.a hw
  have hb3 : pos 3 = 1 := congrArg Quad.b hw
  have hd7 : pos 7 = 2 := congrArg Quad.d hw
  have hd5 : top n 8 5 ∣ n-pos 3 := by rw [he]; exact hd 5
  have hap := FifteenRows.bound2329 hij hj hbad (ht 3) (ht 7) (ht 2)
    (hd 3) hd5 (hd 7) (hd 2) (by omega) (by omega)
  · have h := ProductTree.sound (valid hf hap) hu check0112
    rw [hw] at hl
    change 153000000 ≤ Quad.dot ⟨80,53,53,51⟩ (levels n) + 237 + 57 at hl
    clear * - h hl
    omega

end Erdos699.Peaks.Eight.Product0112
