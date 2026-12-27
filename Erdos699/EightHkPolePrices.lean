module

public import Erdos699.EightHkPairBudget

/-!
# Seven bounds for three-pole minors

There are three estimates involving 2 and 3 and four involving 2 and 7.
Each gives a family of forbidden lower corners for the same four exponents.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Hk
open Nine Nine.Combine

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 26000000
set_option exponentiation.threshold 1000000000

structure PolePrices (x : Quad) : Prop where
  h23b : 251020000000 ≤ pairPrice 5952 6045 0 171 17687 x.a x.b x.d
  h27a : 410630000000 ≤ pairPrice 5324 0 7021 288 15075 x.a x.b x.d
  h27b : 645150000000 ≤ pairPrice 5892 0 6358 564 14808 x.a x.b x.d
  h27c : 260570000000 ≤ pairPrice 5435 0 6842 177 15424 x.a x.b x.d
  h23f : 456000000000 ≤ pairPrice 6922 5376 0 316 16348 x.a x.b x.d
  h23e : 665000000000 ≤ pairPrice 6416 5779 0 530 15989 x.a x.b x.d
  h27d : 571000000000 ≤ pairPrice 6314 0 5911 495 15172 x.a x.b x.d

theorem cut23 {x : Quad} {u v k h C a b : ℕ} (hk : 0 < k)
    (hw : C ≤ pairPrice u v 0 k h x.a x.b x.d)
    (hv : pairPrice u v 0 k h a b 0 < C) :
    (Row.mk ⟨1,1,0,0⟩ ⟨a,b,0,0⟩ (a+b)).holds x := by
  have he := pair_corner_valid (t:=⟨a,b,0,0⟩) hk hw hv
  simpa only [Six2061.cornerRow,Row.holds,Row.value,Nat.min_zero,Nat.add_zero] using he

theorem cut27 {x : Quad} {u z k h C a d : ℕ} (hk : 0 < k)
    (hw : C ≤ pairPrice u 0 z k h x.a x.b x.d)
    (hv : pairPrice u 0 z k h a 0 d < C) :
    (Row.mk ⟨1,0,0,1⟩ ⟨a,0,0,d⟩ (a+d)).holds x := by
  have he := pair_corner_valid (t:=⟨a,0,0,d⟩) hk hw hv
  simpa only [Six2061.cornerRow,Row.holds,Row.value,Nat.min_zero,Nat.add_zero] using he

end Erdos699.Peaks.Eight.Hk
