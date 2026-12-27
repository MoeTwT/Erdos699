module

public import Erdos699.EightResidualPeaks

/-!
# Divisors common to an entire row of the residue triangle

For a fixed prime, removing the largest shared valuation suffices for
all shifts at once. The resulting bound controls the least common
multiple of the gcds, even if they involve disjoint sets of primes.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Residual
open Slots Finset

set_option maxHeartbeats 2500000
set_option exponentiation.threshold 1000000000

def common (n j t : ℕ) : ℕ := (range (t+1)).lcm fun u => Nat.gcd (n-t) (j-u)

theorem common_dvd (n j t : ℕ) : common n j t ∣ n-t :=
  lcm_dvd fun _ _ => Nat.gcd_dvd_left _ _

theorem dvd_common {n j t u : ℕ} (hu : u ≤ t) : Nat.gcd (n-t) (j-u) ∣ common n j t :=
  dvd_lcm (f := fun u => Nat.gcd (n-t) (j-u)) (mem_range.mpr (Nat.lt_succ_of_le hu))

theorem common_mul_dvd {n j t p : ℕ} (hp : p.Prime) (ht : t < n)
    (hd : top n 8 p ∣ n-t) : common n j t * remainderPow n j t p ∣ n-t := by
  have hr : remainderPow n j t p ∣ n-t := (pow_dvd_pow p (Nat.sub_le _ _)).trans hd
  rw [Nat.mul_comm]
  apply (Nat.dvd_div_iff_mul_dvd hr).mp
  apply Finset.lcm_dvd
  intro u hu
  let g := Nat.gcd (n-t) (j-u)
  have hg : g ∣ n-t := Nat.gcd_dvd_left _ _
  apply (Nat.dvd_div_iff_mul_dvd hr).mpr
  rw [Nat.mul_comm]
  apply (Nat.dvd_div_iff_mul_dvd hg).mp
  have hgt : 0 < n-t := by omega
  apply (hp.pow_dvd_iff_le_factorization (Nat.div_pos (Nat.le_of_dvd hgt hg) (Nat.pos_of_dvd_of_pos hg hgt)).ne').mpr
  rw [Nat.factorization_div hg, Finsupp.tsub_apply]
  exact tsub_le_tsub ((hp.pow_dvd_iff_le_factorization hgt.ne').mp hd)
    (le_sup (f:=fun v => (Nat.gcd (n-t) (j-v)).factorization p) hu)

theorem strict_bound {n j t p L : ℕ} (hp : p.Prime) (ht : t < n)
    (hd : top n 8 p ∣ n-t) (hL : 0 < L) (hL' : L ≤ 1000000)
    (he : L ≤ effective n j t p) :
    common n j t ^ 1000000 < n^(1000000-L) := by
  have hnt : 0 < n-t := by omega
  have hg := Nat.pos_of_dvd_of_pos (common_dvd n j t) hnt
  have hpow : n^L < remainderPow n j t p ^ 1000000 := by
    apply Nat.pow_lt_of_lt_clog
    unfold effective at he
    omega
  apply Nat.lt_of_mul_lt_mul_right (a:=n^L)
  calc
    _ < common n j t ^ 1000000 * remainderPow n j t p ^ 1000000 :=
      Nat.mul_lt_mul_of_pos_left hpow (pow_pos hg _)
    _ ≤ n^1000000 := by
      rw [← mul_pow]
      exact Nat.pow_le_pow_left ((Nat.le_of_dvd hnt (common_mul_dvd hp ht hd)).trans
        (Nat.sub_le n t)) _
    _ = _ := by rw [← pow_add, Nat.sub_add_cancel hL']

end Erdos699.Peaks.Eight.Residual
