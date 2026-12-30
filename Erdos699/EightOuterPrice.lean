module

public import Erdos699.EightOuterDefs
import all Erdos699.EightJetNarrow206066707177Price
import all Erdos699.EightClippedPrice
import all Erdos699.EightSupport5102
import all Erdos699.EightRamp

/-! # Four peak costs for the twelve outer cells

The row weights sum to 144. The degree 85 leaves 59 powers of the
row index. Adding twice the total level bound to the bounds for
(33,77,91,58) and (5,17,23,16) gives four times the desired price.
The last bound uses only the full box of levels.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Pencil.Outer
open Finset Slots Nine Residual TwentyFive.Projected
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option exponentiation.threshold 1000000000

private theorem outer_levels {x : Quad} (h : TwentyFive.Balance.Bounds x)
    (hu : Quad.dot ⟨5,17,23,16⟩ x < 43836845) :
    Quad.dot ⟨10,24,29,19⟩ x ≤ 58831961 := by
  have he := Nat.add_le_add (Nat.mul_le_mul_left 2 h.p0)
    (Nat.add_le_add h.p2 (Nat.le_of_lt_succ hu))
  clear h hu
  simp only [Quad.dot] at he ⊢
  omega

private theorem outer_raw {n F C : ℕ} (hn : 16 ≤ n)
    (hf : 0 < F) (hb : F ≤ C * n^85)
    (hv : ∀ p t : ℕ, p.Prime → 8 ≤ p → t < 8 → top n 8 p ∣ n-t →
      weight t * depth n 8 p ≤ F.factorization p) :
    n^59 ≤ 840^144 * C * ∏ p ∈ Erdos699.Peaks.indices 8, top n 8 p ^ weight (slot n p) := by
  have hm : ∑ s ∈ range 8, weight s = 144 := by decide +kernel
  have h1 : n^144 ≤ 2^144 * block n weight := by
    rw [← hm, block, ← prod_pow_eq_pow_sum, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
    apply prod_le_prod
    intro s hs
    rw [← mul_pow]
    exact Nat.pow_le_pow_left (by have := mem_range.mp hs; omega) _
  have h11 := hv 11 (slot n 11) (by decide) (by decide) (slot_lt n 11) (slot_dvd n 11)
  apply Nat.le_of_mul_le_mul_right _ (pow_pos (by omega : 0 < n) 85)
  calc
    _ = n^144 := by rw [← pow_add]
    _ ≤ 2^144 * (F * toll 11 n 144 (slot n) weight) :=
      h1.trans (Nat.mul_le_mul_left _ (sizes (by omega) hm hf h11 hv (slot_lt n) (slot_dvd n)))
    _ ≤ 2^144 * (C * n^85 * toll 11 n 144 (slot n) weight) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hb)
    _ = _ := by
      rw [toll_eq, show (Erdos699.Peaks.indices 8).filter (· ≠ 11) = Erdos699.Peaks.indices 8 by decide +kernel,
        show (840 : ℕ) = 2*420 by decide, mul_pow]
      exact (show ∀ a b c d e : ℕ, a * (b*c*(d*e)) = a*d*b*e*c by intros; ring) _ _ _ _ _

theorem outer_price {n j F Z : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩) (hf : 0 < F) (hb : F ≤ 2^3900 * Z * n^85)
    (hz : Z^1000000 ≤ n^124653)
    (hv : ∀ p t : ℕ, p.Prime → 8 ≤ p → t < 8 → top n 8 p ∣ n-t →
      weight t * depth n 8 p ≤ F.factorization p) : False := by
  have hh := outer_raw (by clear * - hij hj; omega) hf hb hv
  have hc : 840^144 * (2^3900 * Z) ≤ (2:ℕ)^5340 * Z := by
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by decide +kernel)
  have hl := Ord5102.scaled (pos:=slot n) (m:=weight) (X:=Z) (Z:=124653)
    (large hij hj hbad) (by clear * - hij hj; omega) hz
    (hh.trans (Nat.mul_le_mul_right _ hc))
  rw [slot_pack hij hj hbad, hr, show (⟨5,1,0,2⟩ : Quad).map weight = ⟨10,24,29,19⟩
    by decide +kernel] at hl
  change 59000000 ≤ 124653 + Quad.dot ⟨10,24,29,19⟩ (levels n) + 82 + 53 at hl
  have hu := outer_levels (TwentyFive.Balance.bounds hij hj hbad hr)
    (ProductTree.sound (Twin.table hij hj hbad hr) (peak_limits hij hj hbad hr).2.1
      Gaps.validNarrow206066707177)
  clear * - hu hl
  omega

end Erdos699.Peaks.Eight.Quint.Pencil.Outer
