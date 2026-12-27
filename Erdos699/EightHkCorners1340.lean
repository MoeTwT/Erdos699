module

public import Erdos699.EightHkTree1340
public import Erdos699.EightHkPairBudget

/-!
# Forty-seven forbidden corners for the order 1340

The first group uses two and three. The remaining groups use two and seven.
Each test is an integer comparison on the corresponding lower exponents.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord1340
open Nine Nine.Combine Hk FourPoint
set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 22000000
set_option exponentiation.threshold 1000000000

private theorem cut23 {x : Quad} {u v k h C a b : ℕ} (hk : 0 < k)
    (hw : C ≤ pairPrice u v 0 k h x.a x.b x.d)
    (hv : pairPrice u v 0 k h a b 0 < C) :
    (Row.mk ⟨1,1,0,0⟩ ⟨a,b,0,0⟩ (a+b)).holds x := by
  have he := pair_corner_valid (t:=⟨a,b,0,0⟩) hk hw hv
  simpa only [Six2061.cornerRow,Row.holds,Row.value,Nat.min_zero,Nat.add_zero] using he

private theorem cut27 {x : Quad} {u z k h C a d : ℕ} (hk : 0 < k)
    (hw : C ≤ pairPrice u 0 z k h x.a x.b x.d)
    (hv : pairPrice u 0 z k h a 0 d < C) :
    (Row.mk ⟨1,0,0,1⟩ ⟨a,0,0,d⟩ (a+d)).holds x := by
  have he := pair_corner_valid (t:=⟨a,0,0,d⟩) hk hw hv
  simpa only [Six2061.cornerRow,Row.holds,Row.value,Nat.min_zero,Nat.add_zero] using he

theorem last_bounds {x : Quad}
    (h23b : 251020000000 ≤ pairPrice 5952 6045 0 171 17687 x.a x.b x.d)
    (h27a : 410630000000 ≤ pairPrice 5324 0 7021 288 15075 x.a x.b x.d)
    (h27b : 645150000000 ≤ pairPrice 5892 0 6358 564 14808 x.a x.b x.d)
    (h27c : 260570000000 ≤ pairPrice 5435 0 6842 177 15424 x.a x.b x.d)
    : ProductTree.Valid (table.drop 147) x := by
  unfold ProductTree.Valid table
  simp only [List.drop_succ_cons,List.drop_zero,List.forall_mem_cons,List.not_mem_nil,false_implies]
  exact ⟨cut23 (a:=671156) (b:=732500) (by decide) h23b (by decide +kernel),
    cut23 (a:=670155) (b:=734250) (by decide) h23b (by decide +kernel),
    cut23 (a:=669894) (b:=734750) (by decide) h23b (by decide +kernel),
    cut23 (a:=669767) (b:=735000) (by decide) h23b (by decide +kernel),
    cut23 (a:=669055) (b:=736500) (by decide) h23b (by decide +kernel),
    cut23 (a:=668331) (b:=738250) (by decide) h23b (by decide +kernel),
    cut23 (a:=668144) (b:=738750) (by decide) h23b (by decide +kernel),
    cut23 (a:=668054) (b:=739000) (by decide) h23b (by decide +kernel),
    cut23 (a:=667556) (b:=740500) (by decide) h23b (by decide +kernel),
    cut23 (a:=666887) (b:=743000) (by decide) h23b (by decide +kernel),
    cut23 (a:=666624) (b:=744250) (by decide) h23b (by decide +kernel),
    cut23 (a:=666156) (b:=747500) (by decide) h23b (by decide +kernel),
    cut23 (a:=665987) (b:=751000) (by decide) h23b (by decide +kernel),
    cut27 (a:=688426) (d:=860750) (by decide) h27a (by decide +kernel),
    cut27 (a:=688163) (d:=861000) (by decide) h27a (by decide +kernel),
    cut27 (a:=683039) (d:=866500) (by decide) h27a (by decide +kernel),
    cut27 (a:=682833) (d:=866750) (by decide) h27a (by decide +kernel),
    cut27 (a:=679296) (d:=871500) (by decide) h27a (by decide +kernel),
    cut27 (a:=679128) (d:=871750) (by decide) h27a (by decide +kernel),
    cut27 (a:=717824) (d:=794500) (by decide) h27b (by decide +kernel),
    cut27 (a:=717725) (d:=794750) (by decide) h27b (by decide +kernel),
    cut27 (a:=713600) (d:=807250) (by decide) h27b (by decide +kernel),
    cut27 (a:=713534) (d:=807500) (by decide) h27b (by decide +kernel),
    cut27 (a:=710714) (d:=822250) (by decide) h27b (by decide +kernel),
    cut27 (a:=710368) (d:=825500) (by decide) h27b (by decide +kernel),
    cut27 (a:=710004) (d:=831000) (by decide) h27b (by decide +kernel),
    cut27 (a:=709891) (d:=831250) (by decide) h27c (by decide +kernel),
    cut27 (a:=709522) (d:=831500) (by decide) h27c (by decide +kernel),
    cut27 (a:=709162) (d:=831750) (by decide) h27c (by decide +kernel),
    cut27 (a:=708809) (d:=832000) (by decide) h27c (by decide +kernel),
    cut27 (a:=708465) (d:=832250) (by decide) h27c (by decide +kernel),
    cut27 (a:=708128) (d:=832500) (by decide) h27c (by decide +kernel),
    cut27 (a:=707799) (d:=832750) (by decide) h27c (by decide +kernel),
    cut27 (a:=706547) (d:=833750) (by decide) h27c (by decide +kernel),
    cut27 (a:=704846) (d:=835250) (by decide) h27c (by decide +kernel),
    cut27 (a:=704581) (d:=835500) (by decide) h27c (by decide +kernel),
    cut27 (a:=702853) (d:=837250) (by decide) h27c (by decide +kernel),
    cut27 (a:=701323) (d:=839000) (by decide) h27c (by decide +kernel),
    cut27 (a:=701119) (d:=839250) (by decide) h27c (by decide +kernel),
    cut27 (a:=699964) (d:=840750) (by decide) h27c (by decide +kernel),
    cut27 (a:=699783) (d:=841000) (by decide) h27c (by decide +kernel),
    cut27 (a:=697260) (d:=845000) (by decide) h27c (by decide +kernel),
    cut27 (a:=697124) (d:=845250) (by decide) h27c (by decide +kernel),
    cut27 (a:=695260) (d:=849250) (by decide) h27c (by decide +kernel),
    cut27 (a:=694613) (d:=851000) (by decide) h27c (by decide +kernel),
    cut27 (a:=694529) (d:=851250) (by decide) h27c (by decide +kernel),
    cut27 (a:=693788) (d:=853750) (by decide) h27c (by decide +kernel), fun _ => trivial⟩

end Erdos699.Peaks.Eight.Ord1340
