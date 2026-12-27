module

public import Erdos699.EightFourMass
public import Erdos699.EightSix2061Price
public import Erdos699.EightJointSlots

/-!
# Integer tests for the four-pole bounds with equal multiplicities

The numerator estimate is stated separately. The integer B in that
estimate measures the lower bound in millionths of the product kS.
The prices use units of one ten-trillionth of the same product.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Hk
open Nine Nine.Combine FourPoint Six2061
set_option maxHeartbeats 2200000

def RankBound (B : ℕ) : Prop :=
  ∀ {R A : ℕ}, 5000 ≤ R → 0 < A →
    (∀ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ 9 < p) →
      (∏ p ∈ s, p^(best (fun _ => 2500*R) p (250*R))) ≤ A * (∏ p ∈ s, p)^2) →
    (B:ℝ)/1000000 * ((250*R:ℕ):ℝ) * ((10000*R:ℕ):ℝ) ≤ Real.log (A:ℝ)

/-- Sizes of the three pairs meeting zero, the remaining pair at two,
the order of the determinant, and the logarithmic scale. -/
structure Parameters where
  even : ℕ
  odd : ℕ
  three : ℕ
  seven : ℕ
  k : ℕ
  h : ℕ
  hk : 0 < k
  hkodd : k ≤ odd

def Parameters.price (p : Parameters) (a b d : ℕ) : ℕ :=
  let V := p.odd * 693147181
  let T := p.k * 693147180
  V - T + Six2061.peak (p.even * 2079441543 + 2*T - V - (p.h*1000)*a) (4*T) +
    Six2061.peak (p.three * 2197224578 - (p.h*1000)*b) (p.k * 2197224577) +
    Six2061.peak (p.seven * 1945910150 - (p.h*1000)*d) (p.k * 1945910149)

def equal : Parameters := ⟨5000,5000,5000,5000,250,12400,by decide,by decide⟩

def price (a b d : ℕ) : ℕ := equal.price a b d

theorem Parameters.price_anti (p : Parameters) {a b d a' b' d' : ℕ}
    (ha : a ≤ a') (hb : b ≤ b') (hd : d ≤ d') :
    p.price a' b' d' ≤ p.price a b d := by
  have hk := p.hk
  unfold Parameters.price
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add le_rfl
    (peak_mono (by omega) (Nat.sub_le_sub_left (Nat.mul_le_mul_left _ ha) _)))
    (peak_mono (by omega) (Nat.sub_le_sub_left (Nat.mul_le_mul_left _ hb) _)))
    (peak_mono (by omega) (Nat.sub_le_sub_left (Nat.mul_le_mul_left _ hd) _))

theorem price_anti {a b d a' b' d' : ℕ} (ha : a ≤ a') (hb : b ≤ b') (hd : d ≤ d') :
    price a' b' d' ≤ price a b d := equal.price_anti ha hb hd

theorem corner_valid_of_price {x v : Quad} {C : ℕ} (h : C ≤ price x.a x.b x.d)
    (hv : price v.a v.b v.d < C) : (cornerRow v).holds x := by
  simp only [cornerRow, Row.holds, Row.value, one_mul, zero_mul, Nat.zero_min, Nat.add_zero]
  by_contra! h'
  have ha : v.a ≤ x.a := by omega
  have hb : v.b ≤ x.b := by omega
  have hd : v.d ≤ x.d := by omega
  exact (not_lt_of_ge (h.trans (price_anti ha hb hd))) hv

theorem corners_valid_of_price {x : Quad} {C : ℕ} {vs : List Quad}
    (h : C ≤ price x.a x.b x.d)
    (hv : vs.all (fun v => decide (price v.a v.b v.d < C)) = true) :
    ProductTree.Valid (vs.map cornerRow) x := by
  intro r hr
  obtain ⟨v,hm,rfl⟩ := List.mem_map.mp hr
  exact corner_valid_of_price h (of_decide_eq_true (List.all_eq_true.mp hv v hm))

end Erdos699.Peaks.Eight.Hk
