module

public import Erdos699.EightPascalJointPeaks
public import Erdos699.EightAligned87
public import Erdos699.EightHeightLarge
import all Erdos699.EightLiftPeaks5102
import all Erdos699.EightPascalJointPeaks
import all Erdos699.EightPascalDigitBound

/-! # Pricing the interpolation constant at the higher height

The height in placement 5102 pays for the factor 2^5899 with
six units of the exponent and still leaves 700 binary powers.
Keeping the two column sizes together gives 174 more such powers.
-/

@[expose] public section
noncomputable section
namespace Erdos699.PascalBlock
open Finset Peaks Peaks.Slots Peaks.Eight Peaks.Eight.Residual
open Nine FlatThree.P87 LiftDigit
set_option Elab.async false
set_option maxHeartbeats 4200000
set_option exponentiation.threshold 2000000000

private theorem tighten {n x X P : ℕ} (h0 : 0 < n) (hx : 1 < x)
    (hn : x^1100000000 ≤ n) (hr : n^357 ≤ x^5899 * X * P)
    (hp : P^1000000 ≤ n^185750259) :
    n^171249735 * (x^700)^1000000 < X^1000000 := by
  have hc : (x^5899)^1000000 * (x^700)^1000000 < n^6 := by
    apply lt_of_lt_of_le _ (Nat.pow_le_pow_left hn 6)
    rw [← mul_pow, ← pow_add, show 1100000000 = 1100 * 1000000 by decide, pow_mul x 1100,
      pow_right_comm (x^1100) 1000000 6, ← pow_mul x 1100]
    exact Nat.pow_lt_pow_left (Nat.pow_lt_pow_right hx (by decide)) (by decide)
  by_contra! hu
  have h := Nat.pow_le_pow_left hr 1000000
  rw [mul_pow, mul_pow, ← pow_mul n] at h
  apply (lt_irrefl (n^(357*1000000)))
  calc
    _ ≤ _ := h
    _ ≤ (x^5899)^1000000 * (n^171249735 * (x^700)^1000000) * n^185750259 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hu) hp
    _ = ((x^5899)^1000000 * (x^700)^1000000) * (n^171249735 * n^185750259) := by ac_rfl
    _ < _ := Nat.mul_lt_mul_of_pos_right hc (Nat.mul_pos (pow_pos h0 _) (pow_pos h0 _))
    _ = _ := by rw [← pow_add, ← pow_add]

variable {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩)
include hij hj hbad hr

theorem tight_aligned :
    n^171249735 * (2^700)^1000000 < pairedPart n j axis ^ 1000000 := by
  have h0 : 1 < n := by omega
  have hcap := (PeakBoundary.high_total5102 hij hj hbad hr).2
  have hp := bound_peaks h0
  rw [slot_pack hij hj hbad, hr, show (⟨5,1,0,2⟩ : Quad).map m = ⟨33,77,91,58⟩
    by decide +kernel] at hp
  have hh : Quad.dot ⟨33,77,91,58⟩ (levels n) + Quad.sum ⟨33,77,91,58⟩ ≤ 185750259 := by
    change 33*(levels n).a + 77*(levels n).b + 91*(levels n).c + 58*(levels n).d + 259 ≤ 185750259
    omega
  obtain ⟨F,hF,hb,hv⟩ := aligned_witness hij hj (large hij hj hbad)
  have h := Aligned.weighted (M:=444) (E:=357) hij hj (slot_lt n) (slot_dvd n) hbad
    (by decide +kernel) (by decide) hF hb hv
  have hu : 840^444 * (pairedPart n j axis * 2^1585) ≤
      2^5899 * pairedPart n j axis := by
    rw [Nat.mul_comm (pairedPart n j axis), ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by decide +kernel)
  exact tighten (Nat.zero_lt_of_lt h0) (by decide : 1 < 2)
    (CyclicEight.high_height_large hij hj hbad (Or.inr (Or.inl hr)))
    (h.trans (Nat.mul_le_mul_right _ hu))
    (hp.trans (Nat.pow_le_pow_right (Nat.zero_lt_of_lt h0) hh))

theorem tight_residual : (2^874 * both n j)^1000000 < n^2750265 := by
  have h := Nat.mul_le_mul (LiftDigit.side_bound n j) (LiftDigit.side_bound n (n-j))
  rw [Nat.mul_mul_mul_comm, ← mul_pow] at h
  change pairedPart n j axis * both n j ≤ (j*(n-j))^87 at h
  have hq : 4 * (j*(n-j)) ≤ n^2 := by
    have hjn : j ≤ n := by omega
    zify [hjn]
    nlinarith only [sq_nonneg ((n : ℤ) - 2 * j)]
  have ht : pairedPart n j axis * (2^174 * both n j) ≤ n^174 := by
    rw [show (2:ℕ)^174 = 4^87 by decide +kernel, Nat.mul_left_comm]
    apply (Nat.mul_le_mul_left _ h).trans
    rw [← mul_pow]
    apply (Nat.pow_le_pow_left hq _).trans_eq
    rw [← pow_mul]
  have hpos := Nat.mul_pos (pow_pos (by decide : 0 < 2) 174) (joint_pos hij hj)
  apply Nat.lt_of_mul_lt_mul_left (a := n^171249735)
  calc
    _ = (n^171249735 * (2^700)^1000000) * (2^174 * both n j)^1000000 := by
      rw [show (2:ℕ)^874 = 2^700 * 2^174 by rw [← pow_add], Nat.mul_assoc (2^700),
        mul_pow (2^700), Nat.mul_assoc]
    _ < _ := Nat.mul_lt_mul_of_pos_right (tight_aligned hij hj hbad hr) (pow_pos hpos _)
    _ ≤ _ := by
      rw [← mul_pow, ← pow_add]
      apply (Nat.pow_le_pow_left ht _).trans_eq
      rw [← pow_mul]

theorem tight_center {D : ℕ} (hd : D ∣ spareAxis n j * spareAxis n (n-j)) :
    rest8 n j 4 ^ 9000000 * (2^874 * D)^1000000 < n^2750265 := by
  have h : rest8 n j 4 ^ 9 * D ∣ both n j := by
    apply (Nat.mul_dvd_mul_left _ hd).trans
    rw [rest8, mul_pow, Nat.mul_mul_mul_comm]
    exact Nat.mul_dvd_mul (reserve n j) (reserve n (n-j))
  rw [show 9000000 = 9*1000000 by decide, pow_mul, ← mul_pow, Nat.mul_left_comm]
  exact (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.le_of_dvd (joint_pos hij hj) h)) _).trans_lt
    (tight_residual hij hj hbad hr)

theorem tight_missing {D A : ℕ} (hd : D ∣ spareAxis n j * spareAxis n (n-j))
    (ha : n*A ≤ missingThird n * rest8 n j 4) :
    n^6249735 * A^9000000 * (2^874 * D)^1000000 < missingThird n ^ 9000000 := by
  apply Nat.lt_of_mul_lt_mul_right (a := n^2750265)
  calc
    _ = (n*A)^9000000 * (2^874 * D)^1000000 := by
      rw [Nat.mul_right_comm _ ((2^874 * D)^1000000), Nat.mul_right_comm (n ^ 6249735),
        ← pow_add, mul_pow n A]
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ha _)
    _ < _ := by
      rw [mul_pow, Nat.mul_assoc]
      exact Nat.mul_lt_mul_of_pos_left (tight_center hij hj hbad hr hd) (pow_pos (missing_pos n) _)

theorem tight_missing_peaks :
    n^6249735 * (120 * sharedMass n j)^9000000 * (2^874 * sparePeaks n j)^1000000 <
      missingThird n ^ 9000000 :=
  tight_missing hij hj hbad hr (spare_peaks_dvd hij hj hbad hr) (missing_center hij hj hbad hr)

end Erdos699.PascalBlock
