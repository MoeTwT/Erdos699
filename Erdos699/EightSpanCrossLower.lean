module

public import Erdos699.EightSpanCrossBudget
public import Erdos699.EightThreeLower
import all Erdos699.EightThreeLower
import all Erdos699.EightTripleBudget

/-! # The four independent minima at each derivative -/

@[expose] public section
namespace Erdos699.Peaks.Eight.ShortSpan.Three
open Nine

set_option maxHeartbeats 2200000

private theorem pick_power (n m a b : ℕ) :
    n^((decide (n^a ≤ m^b)).toNat*a) * m^((!decide (n^a ≤ m^b)).toNat*b) =
      min (n^a) (m^b) := by
  by_cases h : n^a ≤ m^b
  · simp [h]
  · simp [h, min_eq_right (le_of_not_ge h)]

theorem cross_lower {n m h i d r : ℕ} {u v : Mark} {P Q : List ℕ} {X Y K : Quad}
    (hn : 0 < n) (hl : n^h ≤ m) (hu : m ≤ n^(h+1))
    (hx : Profile P X) (hy : Profile Q Y) (hK : orders r u v = K)
    (hw : ∀ j, h ≤ j → j ≤ h+1 → ∀ s : Mark,
      1000000*(d-i)+161*h+j*1000000 ≤ charge P r u v s + j*readBound Q s.flip) :
    n^(1000000*(d-i)+161*h) * m^1000000 ≤
    min (n^(K.a*X.a)) (m^Y.a) * min (n^(K.b*X.b)) (m^Y.b) *
    min (n^(K.c*X.c)) (m^Y.c) * min (n^(K.d*X.d)) (m^Y.d) := by
  let s : Mark := ⟨decide (n^(K.a*X.a) ≤ m^Y.a), decide (n^(K.b*X.b) ≤ m^Y.b),
    decide (n^(K.c*X.c) ≤ m^Y.c), decide (n^(K.d*X.d) ≤ m^Y.d)⟩
  have he (j : ℕ) (hj : h ≤ j) (hk : j ≤ h+1) :=
    (hw j hj hk s).trans (Nat.add_le_add (charge_le hx r u v s K hK)
      (Nat.mul_le_mul_left _ (hy s.flip)))
  refine (compare hn hl hu he).trans_eq ?_
  rw [← pick_power, ← pick_power, ← pick_power, ← pick_power]
  simp only [Mark.part, Mark.flip, s, pow_add]
  ac_rfl

end Erdos699.Peaks.Eight.ShortSpan.Three
