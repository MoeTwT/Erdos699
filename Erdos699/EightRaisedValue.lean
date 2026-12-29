module

public import Erdos699.EightRaisedBox
public import Erdos699.EightRaisedEscape
public import Erdos699.EightRaisedHeight
public import Erdos699.EightEscape
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Vanishing of a second equation away from all leading multiples

The extra equation can have much larger coefficients than the first.
Omitting the leading monomial and all its possible multiples precludes
divisibility by the prime factor through the candidate.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Raised
open MvPolynomial MonomialOrder Finset
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 12000
set_option exponentiation.threshold 1000000000

private theorem absorb {a n k w g z : ℕ}
    (hn : a^500000000 ≤ n) (hw : w ≤ a^68000) (hz : z ≤ n^k)
    (hd : g ≤ w*z) : g^1000000 ≤ n^(1000000*k+136) := by
  have hw' : w^1000000 ≤ n^136 := by
    refine (Nat.pow_le_pow_left hw _).trans (le_trans ?_ (Nat.pow_le_pow_left hn 136))
    rw [← pow_mul, ← pow_mul]
  apply (Nat.pow_le_pow_left hd _).trans
  rw [mul_pow, Nat.mul_comm 1000000, pow_add, pow_mul, Nat.mul_comm]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left hz _) hw'

/-- A loss of 136 millionths suffices for all the coefficients and overlaps. -/
theorem zero_of_charge {n j k : ℕ} {S : Finset GridPt} {m : GridPt → ℕ} {F : Biv}
    (hn : 2^500000000 ≤ n) (hj : 8 ≤ j) (hjn : j ≤ n)
    (hk : k ≤ 35) (hg : ∀ p ∈ S, p.1 < 8 ∧ p.2 < 8)
    (hm : ∑ p ∈ S, m p ≤ 545)
    (hw : n^(1000000*k+136) < (∏ p ∈ S, Nat.gcd (n-p.1) (j-p.2) ^ m p)^1000000)
    (df : F.totalDegree ≤ k) (bf : ∀ d, (F.coeff d).natAbs ≤ 2^63000)
    (hz : ∀ p ∈ S, ∀ d : Exp2, d 0 + d 1 < m p →
      (shiftAt ![(p.1 : ℤ), (p.2 : ℤ)] F).coeff d = 0) :
    eval ![(n:ℤ),(j:ℤ)] F = 0 := by
  by_contra hne
  have hn8 := hj.trans hjn
  have hc : (indices k).card ≤ 2^10 := by
    rw [Multi.size, Multi.triangle]
    exact (Nat.div_le_div_right (Nat.mul_le_mul (Nat.add_le_add_right hk 1)
      (Nat.add_le_add_right hk 2))).trans (by decide)
  have hv := grid_value df bf hc ((show 0 < 8 by decide).trans_le hn8) hjn
  have hd := weighted_grid_overlap (m := m) hn8 hj hg (fun p hp =>
    eval_dvd_jet ((hg p hp).1.le.trans hn8) ((hg p hp).2.le.trans hj) (hz p hp))
  have hl : 420^(∑ p ∈ S, m p) * 2^(10+63000) ≤ 2^68000 := by
    refine (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 420 ≤ 2^9) _)).trans ?_
    rw [← pow_mul, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by clear * - hm; omega)
  apply hw.not_ge
  refine absorb hn hl (le_refl _) ?_
  rw [Nat.mul_assoc]
  exact (Nat.le_of_dvd (Nat.mul_pos (pow_pos (by decide) _) (Int.natAbs_pos.mpr hne)) hd).trans
    (Nat.mul_le_mul_left _ hv)


theorem force_small {n j k D : ℕ} {S : Finset GridPt} {m : GridPt → ℕ} {F : Biv}
    (hn : 2^500000000 ≤ n) (hj : 8 ≤ j) (hjn : j ≤ n)
    (hk : k ≤ 35) (hD : D ≤ 21) (hg : ∀ p ∈ S, p.1 < 8 ∧ p.2 < 8)
    (hc : (∑ p ∈ S, m p * (m p + 1) / 2) ≤ 545)
    (ht : (∑ p ∈ S, m p * (m p + 1) / 2) + Multi.triangle (k-D) < Multi.triangle k)
    (hw : n^(1000000*k+136) < (∏ p ∈ S, Nat.gcd (n-p.1) (j-p.2) ^ m p)^1000000)
    (hf : F ≠ 0) (df : F.totalDegree ≤ k) (bf : ∀ d, (F.coeff d).natAbs ≤ 2^3740)
    (hz : ∀ p ∈ S, ∀ d : Exp2, d 0 + d 1 < m p → (shiftAt (center p) F).coeff d = 0) :
    ∃ A : Biv, Prime A ∧ A.totalDegree < D ∧ (∀ e, (A.coeff e).natAbs ≤ 2^4000) ∧
      eval ![(n:ℤ),(j:ℤ)] A = 0 := by
  have hm : (∑ p ∈ S, m p) ≤ 545 := by
    refine le_trans (b:=∑ p ∈ S, m p * (m p + 1) / 2) (sum_le_sum ?_) hc
    intro p _
    rcases m p with _|w
    · decide
    rw [Nat.le_div_iff_mul_le (by decide)]
    exact Nat.mul_le_mul_left _ (by omega)
  have hF := zero_of_charge hn hj hjn hk hg hm hw df
    (fun d => (bf d).trans (Nat.pow_le_pow_right (by decide) (by decide))) hz
  obtain ⟨A,ha,hdiv,hA⟩ := prime_at_root _ hf hF
  have da := (totalDegree_le_of_dvd_of_isDomain hdiv hf).trans df
  suffices he : A.totalDegree < D by
    exact ⟨A,ha,he,small_factor hf (df.trans hk) bf hdiv (by omega),hA⟩
  by_contra! h
  let a := degLex.degree A
  let B := (indices (k-D)).image (fun d => a + d)
  have hB : B.card ≤ Multi.triangle (k-D) :=
    Finset.card_image_le.trans_eq (Multi.size _)
  have hi : Multi.triangle k < 2^10 :=
    (Nat.div_le_div_right (Nat.mul_le_mul (Nat.add_le_add_right hk 1)
      (Nat.add_le_add_right hk 2))).trans_lt (by decide : Multi.triangle 35 < 2^10)
  have hu : (63000+3*k+10)*(∑ p ∈ S, m p * (m p + 1) / 2) <
      63000*(Multi.triangle k-B.card) := by
    apply lt_of_le_of_lt (Nat.mul_le_mul_right _ (show 63000+3*k+10 ≤ 63115 by omega))
    omega
  obtain ⟨G,hg0,dg,bg,off,hz'⟩ := weighted_exists_of_bits (T:=B) (m:=m) (r:=63000) hi hg hu
  have hG := zero_of_charge hn hj hjn hk hg hm hw dg bg hz'
  have hv := common_dvd hn ha (da.trans hk) (factor35 hf (df.trans hk) bf hdiv)
    (dg.trans (by omega)) (fun d => (bg d).trans (Nat.pow_le_pow_right (by decide) (by decide))) hA hG
  apply hg0
  refine Escape.standard_zero (F:=A) (fun e he he' => ?_) hv
  change a ≤ e at he'
  have he₁ := mem_indices.mp (support_le dg he)
  have ha₁ : a 0 + a 1 = A.totalDegree := lead_sum A
  have hm0 : a 0 ≤ e 0 := he' 0
  have hm1 : a 1 ≤ e 1 := he' 1
  apply mem_support_iff.mp he
  apply off e
  exact mem_image.mpr ⟨e-a,mem_indices.mpr (by simp only [Finsupp.tsub_apply];omega),
    add_tsub_cancel_of_le he'⟩

end Erdos699.Peaks.Eight.Quint.Raised
