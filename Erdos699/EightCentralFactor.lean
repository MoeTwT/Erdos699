module

public import Erdos699.EightCentralHorner
public import Erdos699.EightFactor27
import Mathlib.Data.Nat.Log

/-!
# From twenty-nine to twenty-seven by omitting three leading multiples

The first equation has small coefficients. A second equation of degree
twenty-nine still exists after deleting every possible leading multiple
of a factor of degree at least twenty-eight.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Raised
open MvPolynomial MonomialOrder Finset Solo ShortSpan
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 12000
set_option exponentiation.threshold 1000000000

variable {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩)
include hij hj hbad hr

private theorem force27 {k D : ℕ} {S : Finset GridPt} {m : GridPt → ℕ} {F : Biv}
    (hn : 2^500000000 ≤ n) (hj8 : 8 ≤ j) (hjn : j ≤ n)
    (hk : k ≤ 29) (hD : D ≤ 28) (hg : ∀ p ∈ S, p.1 < 8 ∧ p.2 < 8)
    (hc : (∑ p ∈ S, m p * (m p + 1) / 2) ≤ 545)
    (ht : (∑ p ∈ S, m p * (m p + 1) / 2) + Multi.triangle (k-D) < Multi.triangle k)
    (hw : n^(1000000*k+136) < (∏ p ∈ S, Nat.gcd (n-p.1) (j-p.2) ^ m p)^1000000)
    (hf : F ≠ 0) (df : F.totalDegree ≤ k) (bf : ∀ d, (F.coeff d).natAbs ≤ 2^3740)
    (hz : ∀ p ∈ S, ∀ d : Exp2, d 0 + d 1 < m p → (shiftAt (center p) F).coeff d = 0) :
    ∃ A : Biv, Prime A ∧ 10 ≤ A.totalDegree ∧ A.totalDegree ≤ 27 ∧ (∀ e, (A.coeff e).natAbs ≤ 2^4000) ∧
      eval ![(n:ℤ),(j:ℤ)] A = 0 := by
  have hm : (∑ p ∈ S, m p) ≤ 545 := by
    refine le_trans (b:=∑ p ∈ S, m p * (m p + 1) / 2) (sum_le_sum ?_) hc
    intro p _
    rcases m p with _|w
    · decide
    rw [Nat.le_div_iff_mul_le (by decide)]
    exact Nat.mul_le_mul_left _ (by omega)
  have hF := zero_of_charge hn hj8 hjn (hk.trans (by decide)) hg hm hw df
    (fun d => (bf d).trans (Nat.pow_le_pow_right (by decide) (by decide))) hz
  obtain ⟨A,ha,hdiv,hA⟩ := prime_at_root _ hf hF
  have da := (totalDegree_le_of_dvd_of_isDomain hdiv hf).trans df
  suffices he : A.totalDegree < D by
    have hu : A.totalDegree ≤ 27 := by omega
    obtain ⟨hlo,hb⟩ := Geo.High.factor27 hij hj hbad hr hf (df.trans hk) bf ha hu hdiv hA
    exact ⟨A,ha,hlo,hu,hb,hA⟩
  by_contra! h
  let a := degLex.degree A
  let B := (indices (k-D)).image (fun d => a + d)
  have hB : B.card ≤ Multi.triangle (k-D) :=
    Finset.card_image_le.trans_eq (Multi.size _)
  have hk35 : k ≤ 35 := by omega
  have hi : Multi.triangle k < 2^10 :=
    (Nat.div_le_div_right (Nat.mul_le_mul (Nat.add_le_add_right hk35 1)
      (Nat.add_le_add_right hk35 2))).trans_lt (by decide : Multi.triangle 35 < 2^10)
  have hu : (63000+3*k+10)*(∑ p ∈ S, m p * (m p + 1) / 2) <
      63000*(Multi.triangle k-B.card) := by
    apply lt_of_le_of_lt (Nat.mul_le_mul_right _ (show 63000+3*k+10 ≤ 63115 by omega))
    omega
  obtain ⟨G,hg0,dg,bg,off,hz'⟩ := weighted_exists_of_bits (T:=B) (m:=m) (r:=63000) hi hg hu
  have hG := zero_of_charge hn hj8 hjn (hk.trans (by decide)) hg hm hw dg bg hz'
  have hv := common_dvd hn ha (da.trans (hk.trans (by decide))) (factor35 hf (df.trans (hk.trans (by decide))) bf hdiv)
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

theorem twentyseven_of_score {S : Finset GridPt} {m : GridPt → ℕ}
    (hg : ∀ p ∈ S, p.1 < 8 ∧ p.2 < 8)
    (hc : (∑ p ∈ S, m p * (m p + 1) / 2) ≤ 460)
    (hw : 29000136 < ∑ p ∈ S, m p * TwentyThree.score n j p) :
    ∃ A : Biv, Prime A ∧ 10 ≤ A.totalDegree ∧ A.totalDegree ≤ 27 ∧
      (∀ e, (A.coeff e).natAbs ≤ 2^4000) ∧ eval ![(n:ℤ),(j:ℤ)] A = 0 := by
  obtain ⟨F,hf,df,bf,hz⟩ := Horner.Nine.interpolate29 (m:=m) hg hc
  refine force27 hij hj hbad hr (D:=28) (k:=29) (m:=m)
    (PeakBoundary.triple_large hij hj hbad (Or.inr (Or.inl hr))) hij.le (by omega)
    (by decide) (by decide) hg (hc.trans (by decide)) ((Nat.add_le_add_right hc _).trans_lt
      (by decide)) ?_ hf df bf hz
  refine (Nat.pow_lt_pow_right (by omega : 1 < n) hw).trans_le ?_
  rw [← prod_pow_eq_pow_sum,← prod_pow]
  refine prod_le_prod fun p hp => ?_
  have hpos : 0 < Nat.gcd (n-p.1) (j-p.2) :=
    Nat.gcd_pos_of_pos_left _ (by have := (hg p hp).1; omega)
  rw [← pow_mul, Nat.mul_comm (m p) 1000000, pow_mul _ 1000000, Nat.mul_comm (m p), pow_mul]
  exact Nat.pow_le_pow_left (Nat.pow_log_le_self n (pow_pos hpos _).ne') _

end Erdos699.Peaks.Eight.Quint.Raised
