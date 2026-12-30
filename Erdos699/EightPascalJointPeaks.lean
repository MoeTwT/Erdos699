module

public import Erdos699.EightPascalDigitBound
import all Erdos699.EightExactRowProduct

/-! # Keeping the peak powers after reserving nine central factors

Subtract nine from each positive axis weight before charging the
two aligned columns at a peak.  This works even for the binary peak,
where one of the two column labels can exceed three.
-/

@[expose] public section
noncomputable section
namespace Erdos699.PascalBlock
open Finset Peaks Peaks.Slots Peaks.Eight Peaks.Eight.Residual
open Nine FlatThree.P87 LiftDigit
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 1000000000

def spareAxis (n x : ℕ) : ℕ :=
  ∏ a ∈ range 8, ((x-a) / Aligned.part n x a) ^ (axis a - 9)

def sparePeaks (n j : ℕ) : ℕ :=
  sharedPower n j 2 ^ 8 * sharedPower n j 3 ^ 43 *
    sharedPower n j 5 ^ 52 * sharedPower n j 7 ^ 34

private theorem reserve (n x : ℕ) :
    axisRest n x 4 ^ 9 * spareAxis n x ∣ remainder n x := by
  let f := fun a => (x-a) / Aligned.part n x a
  have h : axisRest n x 4 ^ 9 ∣ ∏ a ∈ range 8, f a ^ (if a < 4 then 9 else 0 : ℕ) := by
    rw [axisRest, ← prod_pow]
    refine dvd_trans ?_ (prod_dvd_prod_of_subset _ _ _ (range_mono (by decide : 4 ≤ 8)))
    apply prod_dvd_prod_of_dvd
    intro a ha
    rw [ite_eq_left (mem_range.mp ha)]
  apply (Nat.mul_dvd_mul_right h (spareAxis n x)).trans
  rw [spareAxis, remainder, ← prod_mul_distrib]
  apply prod_dvd_prod_of_dvd
  intro a ha
  dsimp only [f]
  rw [← pow_add]
  exact pow_dvd_pow _ ((by decide +kernel :
    ∀ k ∈ range 8, (if k < 4 then 9 else 0 : ℕ) + (axis k - 9) ≤ axis k) a ha)

private theorem spare_axis {x n s p e : ℕ} (hx : 8 < x) (hxn : x ≤ n) (hs : s < 8)
    (hp : p.Prime) (hp8 : p < 8) (hd : p^e ∣ x-s) :
    (p^e)^(axis s - 9) ∣ spareAxis n x := by
  have hc : p.Coprime (Aligned.part n x s) := hp.coprime_iff_not_dvd.mpr fun h =>
    hp8.not_ge (Aligned.large_only (by omega : s < x) hxn hp h)
  have hq : p^e ∣ (x-s)/Aligned.part n x s := by
    apply (hc.pow_left e).dvd_of_dvd_mul_left
    rw [Nat.mul_div_cancel' (Aligned.part_dvd n x s)]
    exact hd
  exact (pow_dvd_pow_of_dvd hq _).trans
    (dvd_prod_of_mem (fun a => ((x-a)/Aligned.part n x a)^(axis a - 9)) (mem_range.mpr hs))

variable {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩)

include hij hj in
private theorem spare_product :
    (∏ p ∈ indices 8, sharedPower n j p ^ (pairedAxis (slot n p) - 18)) ∣
      spareAxis n j * spareAxis n (n-j) := by
  apply RowProduct.combine
  · intro p hp q hq hne
    unfold sharedPower
    exact (((Nat.coprime_primes (mem_filter.mp hp).2 (mem_filter.mp hq).2).mpr hne).pow _ _).pow _ _
  intro p hp
  obtain ⟨hp8,hp⟩ := mem_filter.mp hp
  have hp8' := mem_range.mp hp8
  let t := slot n p
  have ht : t < 8 := slot_lt n p
  obtain ⟨a,ha,he⟩ := exists_mem_eq_sup (range (t+1)) (by simp)
    (fun u => (Nat.gcd (n-t) (j-u)).factorization p)
  have ha' := Nat.le_of_lt_succ (mem_range.mp ha)
  have hd : sharedPower n j p ∣ Nat.gcd (n-t) (j-a) := by
    change p^((range (t+1)).sup fun u => (Nat.gcd (n-t) (j-u)).factorization p) ∣ _
    rw [he]
    exact Nat.ordProj_dvd _ _
  have hl := hd.trans (Nat.gcd_dvd_right _ _)
  have hb := Nat.dvd_sub (hd.trans (Nat.gcd_dvd_left _ _)) hl
  rw [show n-t-(j-a) = n-j-(t-a) by omega] at hb
  have hw : ∀ k ∈ range 8, ∀ u ∈ range (k+1),
      pairedAxis k - 18 ≤ (axis u - 9) + (axis (k-u) - 9) := by decide +kernel
  apply (pow_dvd_pow (sharedPower n j p) (hw t (mem_range.mpr ht) a ha)).trans
  rw [pow_add]
  unfold sharedPower at hl hb ⊢
  exact Nat.mul_dvd_mul (spare_axis hij (by omega) (ha'.trans_lt ht) hp hp8' hl)
    (spare_axis (by omega : 8 < n-j) (Nat.sub_le _ _) ((Nat.sub_le t a).trans_lt ht) hp hp8' hb)

include hij hj hbad hr

theorem spare_peaks_dvd : sparePeaks n j ∣ spareAxis n j * spareAxis n (n-j) := by
  have h := spare_product hij hj
  have hs := (slot_pack hij hj hbad).trans hr
  have h2 : slot n 2 = 5 := congrArg (fun q => q.a) hs
  have h3 : slot n 3 = 1 := congrArg (fun q => q.b) hs
  have h5 : slot n 5 = 0 := congrArg (fun q => q.c) hs
  have h7 : slot n 7 = 2 := congrArg (fun q => q.d) hs
  rw [show indices 8 = {2,3,5,7} by decide +kernel] at h
  simpa [sparePeaks, h2, h3, h5, h7, pairedAxis, Nat.mul_assoc] using h

theorem center_spare_dvd : rest8 n j 4 ^ 9 * sparePeaks n j ∣ both n j := by
  apply (Nat.mul_dvd_mul_left _ (spare_peaks_dvd hij hj hbad hr)).trans
  rw [rest8, mul_pow, Nat.mul_mul_mul_comm]
  exact Nat.mul_dvd_mul (reserve n j) (reserve n (n-j))

omit hbad hr in
private theorem joint_pos : 0 < both n j := by
  have hpos (x : ℕ) (hx : 8 < x) : 0 < remainder n x := by
    apply prod_pos
    intro s hs
    have := mem_range.mp hs
    exact pow_pos (Nat.div_pos (Nat.le_of_dvd (by omega : 0 < x-s) (Aligned.part_dvd n x s))
      (Aligned.part_pos (by omega))) _
  exact Nat.mul_pos (hpos _ hij) (hpos _ (by omega))

theorem center_spare_bound :
    rest8 n j 4 ^ 9000000 * sparePeaks n j ^ 1000000 < n ^ 2750318 := by
  rw [show 9000000 = 9*1000000 by decide, pow_mul, ← mul_pow]
  exact (Nat.pow_le_pow_left (Nat.le_of_dvd (joint_pos hij hj)
    (center_spare_dvd hij hj hbad hr)) _).trans_lt (residual_budget hij hj hbad hr)

theorem missing_spare_bound :
    n ^ 6249682 * (120 * sharedMass n j) ^ 9000000 * sparePeaks n j ^ 1000000 <
      missingThird n ^ 9000000 := by
  have hm : 0 < missingThird n := by
    apply prod_pos
    intro p hp
    dsimp only
    split
    · exact Nat.zero_lt_one
    exact pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
  apply Nat.lt_of_mul_lt_mul_right (a := n ^ 2750318)
  calc
    _ = (n * (120 * sharedMass n j)) ^ 9000000 * sparePeaks n j ^ 1000000 := by
      rw [Nat.mul_right_comm _ (sparePeaks n j ^ 1000000), Nat.mul_right_comm (n ^ 6249682),
        ← pow_add, mul_pow n (120 * sharedMass n j)]
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (missing_center hij hj hbad hr) _)
    _ < _ := by
      rw [mul_pow, Nat.mul_assoc]
      exact Nat.mul_lt_mul_of_pos_left (center_spare_bound hij hj hbad hr) (pow_pos hm _)

end Erdos699.PascalBlock
