module

public import Erdos699.EightTrioDefs
import all Erdos699.EightJetRimEndpointPrice
import all Erdos699.EightJetRisePrices
import all Erdos699.EightClippedPrice
import all Erdos699.EightSupport5102
import all Erdos699.EightRamp

/-! # Four peak costs for three directions

The eight weights sum to 118. Subtracting the degree 69 leaves 49
powers of the row index. Three full-box product tree certificates
with coefficients 2, 1, 1 bound five times the cost of the four
peaks, giving the integer upper bound 48882268.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Pencil.Trio
open Finset Slots Nine Residual TwentyFive.Projected
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option exponentiation.threshold 1000000000

private theorem trio_levels {x : Quad}
    (hs : Quad.dot ⟨9,25,33,19⟩ x < 61842281)
    (hr : Quad.dot ⟨10,26,33,20⟩ x < 63928421)
    (hu : Quad.dot ⟨7,24,31,17⟩ x < 56798361) :
    Quad.dot ⟨7,20,26,15⟩ x ≤ 48882268 := by
  have he := Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.le_of_lt_succ hs))
    (Nat.add_le_add (Nat.le_of_lt_succ hr) (Nat.le_of_lt_succ hu))
  clear hs hr hu
  simp only [Quad.dot] at he ⊢
  omega

private theorem trio_raw {n F C : ℕ} (hn : 16 ≤ n)
    (hf : 0 < F) (hb : F ≤ C * n^69)
    (hv : ∀ p t : ℕ, p.Prime → 8 ≤ p → t < 8 → top n 8 p ∣ n-t →
      weight t * depth n 8 p ≤ F.factorization p) :
    n^49 ≤ 840^118 * C * ∏ p ∈ Erdos699.Peaks.indices 8, top n 8 p ^ weight (slot n p) := by
  have hm : ∑ s ∈ range 8, weight s = 118 := by decide +kernel
  have h1 : n^118 ≤ 2^118 * block n weight := by
    rw [← hm, block, ← prod_pow_eq_pow_sum, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
    apply prod_le_prod
    intro s hs
    rw [← mul_pow]
    exact Nat.pow_le_pow_left (by have := mem_range.mp hs; omega) _
  have h11 := hv 11 (slot n 11) (by decide) (by decide) (slot_lt n 11) (slot_dvd n 11)
  apply Nat.le_of_mul_le_mul_right _ (pow_pos (by omega : 0 < n) 69)
  calc
    _ = n^118 := by rw [← pow_add]
    _ ≤ 2^118 * (F * toll 11 n 118 (slot n) weight) :=
      h1.trans (Nat.mul_le_mul_left _ (sizes (by omega) hm hf h11 hv (slot_lt n) (slot_dvd n)))
    _ ≤ 2^118 * (C * n^69 * toll 11 n 118 (slot n) weight) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hb)
    _ = _ := by
      rw [toll_eq, show (Erdos699.Peaks.indices 8).filter (· ≠ 11) = Erdos699.Peaks.indices 8 by decide +kernel,
        show (840 : ℕ) = 2*420 by decide, mul_pow]
      exact (show ∀ a b c d e : ℕ, a * (b*c*(d*e)) = a*d*b*e*c by intros; ring) _ _ _ _ _

theorem trio_price {n j F Z : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩) (hf : 0 < F) (hb : F ≤ 2^3900 * Z * n^69)
    (hz : Z^1000000 ≤ n^117613)
    (hv : ∀ p t : ℕ, p.Prime → 8 ≤ p → t < 8 → top n 8 p ∣ n-t →
      weight t * depth n 8 p ≤ F.factorization p) : False := by
  have hh := trio_raw (by clear * - hij hj; omega) hf hb hv
  have hc : 840^118 * (2^3900 * Z) ≤ (2:ℕ)^5080 * Z := by
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by decide +kernel)
  have hl := Ord5102.scaled (pos:=slot n) (m:=weight) (X:=Z) (Z:=117613)
    (large hij hj hbad) (by clear * - hij hj; omega) hz
    (hh.trans (Nat.mul_le_mul_right _ hc))
  rw [slot_pack hij hj hbad, hr, show (⟨5,1,0,2⟩ : Quad).map weight = ⟨7,20,26,15⟩
    by decide +kernel] at hl
  change 49000000 ≤ 117613 + Quad.dot ⟨7,20,26,15⟩ (levels n) + 68 + 50 at hl
  have ht := Twin.table hij hj hbad hr
  have hx := (peak_limits hij hj hbad hr).2.1
  have hu := trio_levels
    (ProductTree.sound ht hx Gaps.riseValid6061667077)
    (ProductTree.sound ht hx Gaps.riseValid606165)
    (ProductTree.sound ht hx Gaps.valid6070717677)
  clear * - hu hl
  omega

end Erdos699.Peaks.Eight.Quint.Pencil.Trio
