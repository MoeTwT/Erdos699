module

public import Erdos699.EightHighSixteen
public import Erdos699.EightGeoSignedShapes
import all Erdos699.EightGeoSignedTwenty

/-!
# A score bound through degree fifteen for any number of marks

Retaining the actual degree of the interpolating polynomial lets us
apply the uniform nonvanishing result before counting marks.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.TwentyFive
open MvPolynomial Finset Solo ShortSpan Centered TwentyFour TwentyThree
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 1000000000

private theorem exact_root {n j k : ℕ} {S : Finset GridPt} {m : GridPt → ℕ}
    (hn : 2^500000000 ≤ n) (hj : 8 ≤ j) (hjn : j ≤ n)
    (hk : k ≤ 20) (hg : ∀ p ∈ S, p.1 < 8 ∧ p.2 < 8)
    (ht : (∑ p ∈ S, m p * (m p + 1) / 2) ≤ budget k)
    (hw : n^(1000000*k+12) < (∏ p ∈ S, Nat.gcd (n-p.1) (j-p.2) ^ m p)^1000000) :
    ∃ F : Biv, F ≠ 0 ∧ F.totalDegree ≤ k ∧ (∀ d, (F.coeff d).natAbs ≤ 2^3825) ∧
      eval ![(n:ℤ),(j:ℤ)] F = 0 := by
  obtain ⟨F,hf,df,bf,hz⟩ := interpolate hk hg ht
  refine ⟨F,hf,df,bf,?_⟩
  by_contra hne
  have hn8 := hj.trans hjn
  have hc : (indices k).card ≤ 2^8 := by
    rw [Multi.size, Multi.triangle]
    exact (Nat.div_le_div_right (Nat.mul_le_mul (Nat.add_le_add_right hk 1)
      (Nat.add_le_add_right hk 2))).trans (by decide)
  have hm : (∑ p ∈ S, m p) ≤ 231 := by
    refine le_trans (b:=∑ p ∈ S, m p * (m p + 1) / 2) (sum_le_sum ?_) ?_
    · intro p _
      rcases m p with _|w
      · decide
      rw [Nat.le_div_iff_mul_le (by decide)]
      exact Nat.mul_le_mul_left _ (by omega)
    · exact ht.trans ((Nat.sub_le _ _).trans (Nat.div_le_div_right
        (Nat.mul_le_mul (Nat.add_le_add_right hk 1) (Nat.add_le_add_right hk 2))))
  have hv := grid_value df bf hc ((show 0 < 8 by decide).trans_le hn8) hjn
  have hd := weighted_grid_overlap (m := m) hn8 hj hg (fun p hp =>
    eval_dvd_jet ((hg p hp).1.le.trans hn8) ((hg p hp).2.le.trans hj) (hz p hp))
  have hl : 420^(∑ p ∈ S, m p) * 2^(8+3825) ≤ 2^6000 := by
    refine (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 420 ≤ 2^9) _)).trans ?_
    rw [← pow_mul, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by clear * - hm; omega)
  apply hw.not_ge
  refine absorb hn hl (le_refl _) ?_
  rw [Nat.mul_assoc]
  exact (Nat.le_of_dvd (Nat.mul_pos (pow_pos (by decide) _) (Int.natAbs_pos.mpr hne)) hd).trans
    (Nat.mul_le_mul_left _ hv)

theorem score_bound {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩)
    {k : ℕ} (hk : k ≤ 15) (m : GridPt → ℕ)
    (ht : (∑ p ∈ points n j, m p * (m p + 1) / 2) ≤ budget k) :
    (∑ p ∈ points n j, m p * TwentyThree.score n j p) ≤ 1000000*k+12 := by
  by_contra! h
  have hp : Three.placement (residues n 3) := Or.inr (Or.inl hr)
  suffices hr' : ∃ F : Biv, F ≠ 0 ∧ F.totalDegree ≤ k ∧ (∀ d, (F.coeff d).natAbs ≤ 2^3825) ∧
      eval ![(n:ℤ),(j:ℤ)] F = 0 by
    obtain ⟨F,hf,hd,hb,hz⟩ := hr'
    exact Geo.High.degree_fifteen hij hj hbad hr hf (hd.trans hk)
      (fun e => (hb e).trans (Nat.pow_le_pow_right (by decide) (by decide : 3825 ≤ 3840))) hz
  apply exact_root (PeakBoundary.triple_large hij hj hbad hp) hij.le (by omega)
    (hk.trans (by decide)) (point_bounds hij hj hbad) ht
  refine (Nat.pow_lt_pow_right (by omega : 1 < n) h).trans_le ?_
  rw [← prod_pow_eq_pow_sum,← prod_pow]
  refine prod_le_prod fun p hp => ?_
  have hpos : 0 < Nat.gcd (n-p.1) (j-p.2) :=
    Nat.gcd_pos_of_pos_left _ (by have := (mem_points.mp hp).1; omega)
  rw [← pow_mul, Nat.mul_comm (m p) 1000000, pow_mul _ 1000000, Nat.mul_comm (m p), pow_mul]
  exact Nat.pow_le_pow_left (Nat.pow_log_le_self n (pow_pos hpos _).ne') _

variable {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩)
include hij hj hbad hr

theorem cap {k c z : ℕ} (hk : k ≤ 15)
    (hp : Pick (score n j) (freeSet n j ∪ occupiedPoints n j) c z)
    (ht : c ≤ budget k) : z ≤ 1000000*k+12 := by
  rw [free_rows_union] at hp
  obtain ⟨m,hm,hw⟩ := hp
  exact hw.trans (score_bound hij hj hbad hr hk m (hm.trans ht))

theorem sixteen_free : 16 ≤ (freeSet n j).card := by
  by_contra! h
  have hp : Three.placement (residues n 3) := Or.inr (Or.inl hr)
  have hf := free_low hij hj hbad hp
  change 4000000 ≤ massOf (score n j) (freeSet n j) + 2000*(24-(freeSet n j).card) + 40 at hf
  have ho := occupiedPoints_le hij hj hbad
  have hw := mass_log (by omega : 1 < n) (occupiedPoints_weight hij hj hbad hp)
  change 1098870 < massOf (score n j) (occupiedPoints n j) + (occupiedPoints n j).card at hw
  have hs := (Pick.flat (score n j) 3 (rfl : (freeSet n j).card = _)).join
    (Pick.flat (score n j) 1 (rfl : (occupiedPoints n j).card = _)) (free_rows_split n j)
  by_cases hl : (freeSet n j).card ≤ 13
  · have hq := cap hij hj hbad hr (by decide : 12 ≤ 15) hs (by
      change (freeSet n j).card * 6 + (occupiedPoints n j).card * 1 ≤ 90
      omega)
    omega
  have hq := cap hij hj hbad hr (by decide : 13 ≤ 15) hs (by
    change (freeSet n j).card * 6 + (occupiedPoints n j).card * 1 ≤ 104
    omega)
  omega

end Erdos699.Peaks.Eight.Quint.TwentyFive
