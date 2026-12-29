module

public import Erdos699.EightSplitCollision
public import Erdos699.EightResidualSlots
import all Erdos699.EightRamp

/-!
# A weighted inequality for any number of admissible columns

The weight keeps the exact loss of the diagonal for each row of the
residue triangle. The factor 840 clears all eight denominators.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.SplitSieve
open Finset Slots PairMass Nine Residual

set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 1000000000

def w (R t : ℕ) : ℕ := R * (840 / (t+1)) - 840

private theorem collision_weight {t R c : ℕ} (ht : t < 8)
    (h : R^2 ≤ (t+1)*(c+R)) : w R t * R ≤ c * 840 := by
  have he : 840 / (t+1) * (t+1) = 840 :=
    (show ∀ t ∈ range 8, 840 / (t+1) * (t+1) = 840 by decide +kernel) t (mem_range.mpr ht)
  have hb := Nat.mul_le_mul_left (840 / (t+1)) h
  rw [← Nat.mul_assoc, he, Nat.mul_add, sq, ← Nat.mul_assoc, Nat.mul_comm _ R, ← Nat.mul_assoc] at hb
  rw [w, Nat.sub_mul, Nat.mul_comm c]
  exact Nat.sub_le_iff_le_add.mpr hb

def charge (n R : ℕ) := ∏ p ∈ primes n, top n 8 p ^ w R (n%p)

variable {n j R : ℕ}

theorem charge_upper {S : Finset ℕ} (hS : ∀ x ∈ S, Allowed n x)
    (ht : ∀ p ∈ primes n, n % p < 8) (hR : S.card = R) (hr : 0 < R) :
    charge n R ≤ n ^ ((R-1)*840) := by
  have hu := Nat.pow_le_pow_left (collision_upper hS) 840
  rw [hR, ← pow_mul, Nat.mul_comm R, Nat.mul_right_comm, pow_mul] at hu
  by_contra! H
  apply (Nat.pow_lt_pow_left H hr.ne').not_ge
  apply le_trans _ hu
  rw [charge, ← prod_pow, ← prod_pow]
  apply prod_le_prod
  intro p hp
  rw [← pow_mul, ← pow_mul]
  apply Nat.pow_le_pow_right (pow_pos (PairMass.mem hp).1.pos _)
  have hl := collision_lower hS hp
  rw [hR] at hl
  exact collision_weight (ht p hp) hl

private theorem charge_factor (hn : 8 ≤ n) (hF : 0 < charge n R)
    (p t : ℕ) (hp : p.Prime) (hpi : 8 ≤ p) (ht : t < 8) (hd : top n 8 p ∣ n-t) :
    w R t * depth n 8 p ≤ (charge n R).factorization p := by
  by_cases h : depth n 8 p = 0
  · simp [h]
  have h9 : 8 < p := lt_of_le_of_ne hpi (by rintro rfl; exact (by decide : ¬Nat.Prime 8) hp)
  have he : n%p = t := residue (by omega) (by omega) ((dvd_pow_self p h).trans hd)
  have hc : p ∣ n.choose 8 := E699B3.dvd_choose_of_digit hp hn (by decide : 0 < 1)
    (by rw [pow_one, he, Nat.mod_eq_of_lt h9]; exact ht)
  have hm : p ∈ primes n := mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
    ⟨hp,hc,Nat.choose_ne_zero hn⟩,hpi⟩
  apply (hp.pow_dvd_iff_le_factorization hF.ne').mp
  rw [Nat.mul_comm, pow_mul]
  have hv := dvd_prod_of_mem (fun q => top n 8 q ^ w R (n%q)) hm
  rw [he] at hv
  exact hv

/-- The larger sieve and the individual peak heights impose this inequality
on every subset of R columns, including the endpoints 0 and n. -/
theorem weight_lower (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    {S : Finset ℕ} (hS : ∀ x ∈ S, Allowed n x) (hr : 0 < R) (hR : R ≤ S.card)
    {M E : ℕ} (hm : ∑ t ∈ range 8, w R t = M) (he : E+(R-1)*840 = M) :
    let v := (residues n 3).map (w R)
    E * 1000000 ≤ v.dot (levels n) + v.sum + 10*M/100 := by
  obtain ⟨T,hT,hcard⟩ := exists_subset_card_eq hR
  have hb := charge_upper (fun x hx => hS x (hT hx))
    (fun _ hp => (point hij hj hbad hp).1) hcard hr
  have hF : 0 < charge n R := prod_pos fun _ hp => pow_pos (pow_pos (PairMass.mem hp).1.pos _) _
  have ht := slot_lt n
  have hd := slot_dvd n
  rw [← slot_pack hij hj hbad]
  apply Nine.weight_lower (pos:=slot n) (m:=w R) (large hij hj hbad) (by omega)
  have h1 : n^M ≤ 2^M * block n (w R) := by
    rw [← hm, block, ← prod_pow_eq_pow_sum, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
    apply prod_le_prod
    intro s hs
    rw [← mul_pow]
    exact Nat.pow_le_pow_left (by have := mem_range.mp hs; omega) _
  have hv := charge_factor (by omega) hF
  have h11 := hv 11 (slot n 11) (by decide) (by decide) (ht 11) (hd 11)
  have h2 := sizes (by omega) hm hF h11 hv ht hd
  rw [toll_eq, show (indices 8).filter (· ≠ 11) = indices 9 by decide +kernel] at h2
  have hc : 840^M ≤ (2:ℕ)^(10*M) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  apply Nat.le_of_mul_le_mul_right _ (pow_pos (by omega : 0 < n) ((R-1)*840))
  calc
    _ = n^M := by rw [← pow_add, he]
    _ ≤ _ := h1.trans (Nat.mul_le_mul_left _ h2)
    _ = 840^M * (∏ p ∈ indices 9, top n 8 p ^ w R (slot n p)) * charge n R := by
      rw [show (840 : ℕ) = 2*420 by decide, mul_pow]
      exact (show ∀ a b c d : ℕ, a * (b*(c*d)) = a*c*d*b by intros; ring) _ _ _ _
    _ ≤ _ := by
      apply Nat.mul_le_mul _ hb
      apply Nat.mul_le_mul hc
      apply prod_le_prod
      intro p hmem
      apply Nat.pow_le_pow_left
      apply Nat.pow_le_pow_right (mem_filter.mp hmem).2.pos
      exact Finset.sup_le (fun s hs =>
        le_sup (f := fun t => (n-t).factorization p) (range_mono (by decide : 8 ≤ 9) hs))

end Erdos699.Peaks.Eight.SplitSieve
