module

public import Erdos699.EightTangentCore
public import Erdos699.EightProjectedRows
public import Erdos699.EightHighTotal5102
public import Erdos699.EightHighSharper5102
public import Erdos699.EightSupport5102
import all Erdos699.EightSupport5102
import all Erdos699.EightRamp

/-! # The four small-prime costs of the two-direction interpolation

The prescribed row orders sum to 38.  Subtracting the degree 27
leaves 11 powers of n.  At the four peaks the weights are 2,4,6,3.
The two weighted level estimates and the coordinate bounds leave a
strict gap even after paying for the interpolation constant and an
auxiliary factor whose millionth power is at most n^77188.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Pencil
open Finset Slots Nine Residual
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option exponentiation.threshold 1000000000

private theorem combine_levels {x : Quad}
    (h1 : 2*x.sum + x.b + x.c ≤ 7167500)
    (h2 : 33*x.a + 77*x.b + 91*x.c + 58*x.d ≤ 185750000)
    (hb : 616200 ≤ x.b) (hc : x.c ≤ 833899) :
    Quad.dot ⟨2,4,6,3⟩ x ≤ 10922754 := by
  have h := Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 17 h1)
    (Nat.mul_le_mul_left 2 h2)) (Nat.mul_le_mul_left 67 hc)
  clear h1 h2 hc
  simp only [Quad.sum, Quad.dot] at h ⊢
  omega

private theorem raw {n F C : ℕ} (hn : 16 ≤ n)
    (hf : 0 < F) (hb : F ≤ C * n^27)
    (hv : ∀ p t : ℕ, p.Prime → 8 ≤ p → t < 8 → top n 8 p ∣ n-t →
      orders t * depth n 8 p ≤ F.factorization p) :
    n^11 ≤ 840^38 * C * ∏ p ∈ Erdos699.Peaks.indices 8, top n 8 p ^ orders (slot n p) := by
  have hm : ∑ s ∈ range 8, orders s = 38 := by decide +kernel
  have h1 : n^38 ≤ 2^38 * block n orders := by
    rw [← hm, block, ← prod_pow_eq_pow_sum, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
    apply prod_le_prod
    intro s hs
    rw [← mul_pow]
    exact Nat.pow_le_pow_left (by have := mem_range.mp hs; omega) _
  have h11 := hv 11 (slot n 11) (by decide) (by decide) (slot_lt n 11) (slot_dvd n 11)
  apply Nat.le_of_mul_le_mul_right _ (pow_pos (by omega : 0 < n) 27)
  calc
    _ = n^38 := by rw [← pow_add]
    _ ≤ 2^38 * (F * toll 11 n 38 (slot n) orders) :=
      h1.trans (Nat.mul_le_mul_left _ (sizes (by omega) hm hf h11 hv (slot_lt n) (slot_dvd n)))
    _ ≤ 2^38 * (C * n^27 * toll 11 n 38 (slot n) orders) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hb)
    _ = _ := by
      rw [toll_eq, show (Erdos699.Peaks.indices 8).filter (· ≠ 11) = Erdos699.Peaks.indices 8 by decide +kernel,
        show (840 : ℕ) = 2*420 by decide, mul_pow]
      exact (show ∀ a b c d e : ℕ, a * (b*c*(d*e)) = a*d*b*e*c by intros; ring) _ _ _ _ _

theorem price_with {n j F Z : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩) (hf : 0 < F) (hb : F ≤ 2^3900 * Z * n^27)
    (hz : Z^1000000 ≤ n^77188)
    (hv : ∀ p t : ℕ, p.Prime → 8 ≤ p → t < 8 → top n 8 p ∣ n-t →
      orders t * depth n 8 p ≤ F.factorization p) : False := by
  have hh := raw (by clear * - hij hj; omega) hf hb hv
  have hc : 840^38 * (2^3900 * Z) ≤ (2:ℕ)^4280 * Z := by
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by decide +kernel)
  have hl := Ord5102.scaled (pos:=slot n) (m:=orders) (X:=Z) (Z:=77188)
    (large hij hj hbad) (by clear * - hij hj; omega) hz
    (hh.trans (Nat.mul_le_mul_right _ hc))
  rw [slot_pack hij hj hbad, hr, show (⟨5,1,0,2⟩ : Quad).map orders = ⟨2,4,6,3⟩
    by decide +kernel] at hl
  change 11000000 ≤ 77188 + Quad.dot ⟨2,4,6,3⟩ (levels n) + 15 + 42 at hl
  have hbox := TwentyFive.Projected.peak_limits hij hj hbad hr
  have hu := combine_levels (PeakBoundary.sharper5102 hij hj hbad hr).2
    (PeakBoundary.high_total5102 hij hj hbad hr).2 hbox.1.2.1 hbox.2.1.2.2.1
  clear * - hu hl
  omega

theorem price {n j F : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩) (hf : 0 < F) (hb : F ≤ 2^3900 * n^27)
    (hv : ∀ p t : ℕ, p.Prime → 8 ≤ p → t < 8 → top n 8 p ∣ n-t →
      orders t * depth n 8 p ≤ F.factorization p) : False := by
  refine price_with (Z:=1) hij hj hbad hr hf ?_ ?_ hv
  · rw [Nat.mul_one]
    exact hb
  rw [one_pow]
  exact pow_pos (by clear * - hij hj; omega : 0 < n) _

end Erdos699.Peaks.Eight.Quint.Pencil
