module

public import Erdos699.EightFocusDefs
import all Erdos699.EightJetRimEndpointPrice
import all Erdos699.EightJetRisePrices
import all Erdos699.EightJetNarrow206066707176Price
import all Erdos699.EightClippedPrice
import all Erdos699.EightSupport5102
import all Erdos699.EightRamp

/-! # Four peak costs for the fourteen central cells

Three product tree certificates bound the levels throughout the full
box. Together with the global bound for (33,77,91,58), the coefficients
46, 15, 375 and 37 give 927 times the desired price. The integer upper
bound is 35923187, leaving 76715 units after rounding and constants.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Pencil.Focus
open Finset Slots Nine Residual TwentyFive.Balance TwentyFive.Projected
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option exponentiation.threshold 1000000000

private theorem focus_levels {x : Quad} (h : Bounds26 x)
    (hr : Quad.dot ⟨18,44,56,35⟩ x < 109883161)
    (hu : Quad.dot ⟨7,24,31,17⟩ x < 56798361)
    (hv : Quad.dot ⟨6,19,26,17⟩ x < 48882781) :
    Quad.dot ⟨5,15,19,11⟩ x ≤ 35923187 := by
  have he := Nat.add_le_add
    (Nat.add_le_add (Nat.mul_le_mul_left 46 h.base.p2) (Nat.mul_le_mul_left 15 (Nat.le_of_lt_succ hr)))
    (Nat.add_le_add (Nat.mul_le_mul_left 375 (Nat.le_of_lt_succ hu))
      (Nat.mul_le_mul_left 37 (Nat.le_of_lt_succ hv)))
  clear h hr hu hv
  simp only [Quad.dot] at he ⊢
  omega

private theorem focus_raw {n F C : ℕ} (hn : 16 ≤ n)
    (hf : 0 < F) (hb : F ≤ C * n^51)
    (hv : ∀ p t : ℕ, p.Prime → 8 ≤ p → t < 8 → top n 8 p ∣ n-t →
      weight t * depth n 8 p ≤ F.factorization p) :
    n^36 ≤ 840^87 * C * ∏ p ∈ Erdos699.Peaks.indices 8, top n 8 p ^ weight (slot n p) := by
  have hm : ∑ s ∈ range 8, weight s = 87 := by decide +kernel
  have h1 : n^87 ≤ 2^87 * block n weight := by
    rw [← hm, block, ← prod_pow_eq_pow_sum, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
    apply prod_le_prod
    intro s hs
    rw [← mul_pow]
    exact Nat.pow_le_pow_left (by have := mem_range.mp hs; omega) _
  have h11 := hv 11 (slot n 11) (by decide) (by decide) (slot_lt n 11) (slot_dvd n 11)
  apply Nat.le_of_mul_le_mul_right _ (pow_pos (by omega : 0 < n) 51)
  calc
    _ = n^87 := by rw [← pow_add]
    _ ≤ 2^87 * (F * toll 11 n 87 (slot n) weight) :=
      h1.trans (Nat.mul_le_mul_left _ (sizes (by omega) hm hf h11 hv (slot_lt n) (slot_dvd n)))
    _ ≤ 2^87 * (C * n^51 * toll 11 n 87 (slot n) weight) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hb)
    _ = _ := by
      rw [toll_eq, show (Erdos699.Peaks.indices 8).filter (· ≠ 11) = Erdos699.Peaks.indices 8 by decide +kernel,
        show (840 : ℕ) = 2*420 by decide, mul_pow]
      exact (show ∀ a b c d e : ℕ, a * (b*c*(d*e)) = a*d*b*e*c by intros; ring) _ _ _ _ _

theorem focus_price {n j F Z : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩) (hf : 0 < F) (hb : F ≤ 2^3900 * Z * n^51)
    (hz : Z^1000000 ≤ n^76715)
    (hv : ∀ p t : ℕ, p.Prime → 8 ≤ p → t < 8 → top n 8 p ∣ n-t →
      weight t * depth n 8 p ≤ F.factorization p) : False := by
  have hh := focus_raw (by clear * - hij hj; omega) hf hb hv
  have hc : 840^87 * (2^3900 * Z) ≤ (2:ℕ)^4770 * Z := by
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by decide +kernel)
  have hl := Ord5102.scaled (pos:=slot n) (m:=weight) (X:=Z) (Z:=76715)
    (large hij hj hbad) (by clear * - hij hj; omega) hz
    (hh.trans (Nat.mul_le_mul_right _ hc))
  rw [slot_pack hij hj hbad, hr, show (⟨5,1,0,2⟩ : Quad).map weight = ⟨5,15,19,11⟩
    by decide +kernel] at hl
  change 36000000 ≤ 76715 + Quad.dot ⟨5,15,19,11⟩ (levels n) + 50 + 47 at hl
  have ht := Twin.table hij hj hbad hr
  have hx := (peak_limits hij hj hbad hr).2.1
  have hu := focus_levels (bounds26 hij hj hbad hr)
    (ProductTree.sound ht hx Gaps.riseValid60616676)
    (ProductTree.sound ht hx Gaps.valid6070717677)
    (ProductTree.sound ht hx Gaps.validNarrow206066707176)
  clear * - hu hl
  omega

end Erdos699.Peaks.Eight.Quint.Pencil.Focus
