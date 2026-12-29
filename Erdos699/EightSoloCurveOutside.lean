module

public import Erdos699.EightSoloCurveMass
import all Erdos699.EightGridSupport

/-!
# Quantitative cost of omitting all but thirteen marks

A quartic without a Y⁴ term through any thirteen grid points cannot
vanish at the candidate once a row contains four large marks. This
bounds the product of all prime powers on the prescribed set. After
allowing one additional line the remaining powers still have positive
weight uniformly in the row number.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quartic025
open Finset Slots ShortSpan PairMass LineCover

set_option Elab.async false
set_option exponentiation.threshold 1000000000
set_option maxHeartbeats 1500000

variable {n j : ℕ} {S : Finset (ℕ × ℕ)}

private theorem high_four_weight (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    {M : ℕ} (hm : M^1000000 ≤ n^1071908) :
    (2^145*n^4)*M < ∏ p ∈ primes n, top n 8 p := by
  have hn : 0 < n := by omega
  let A := M * 2^145
  have ha : A^1000000 ≤ n^1071910 := by
    have hc := GridSupport.scale_bound (by decide : 0 < 2) (le_refl ((2:ℕ)^145))
      (large hij hj hbad) (by decide : 145*1000000 ≤ 100000000*2)
    unfold A
    rw [show 1071910 = 1071908+2 by decide,pow_add,mul_pow]
    exact Nat.mul_le_mul hm hc
  let D := max 1 (A/n)
  have hd : D^1000000 ≤ n^71910 := by
    unfold D
    rcases le_total 1 (A/n) with h|h
    · rw [max_eq_right h]
      apply Nat.le_of_mul_le_mul_right _ (pow_pos hn 1000000)
      rw [← mul_pow, ← pow_add]
      exact (Nat.pow_le_pow_left (Nat.div_mul_le_self A n) _).trans ha
    rw [max_eq_left h,one_pow]
    exact Nat.one_le_pow _ _ hn
  have hD : A ≤ D*16*n := calc
    A ≤ (A/n+1)*n := ((Nat.div_lt_iff_lt_mul hn).mp (Nat.lt_succ_self _)).le
    _ ≤ _ := Nat.mul_le_mul_right n (by unfold D; clear * -; omega)
  refine lt_of_le_of_lt ?_ (LineCover.high_with hij hj hbad hd)
  calc
    _ = A*n^4 := by unfold A; ring
    _ ≤ (D*16*n)*n^4 := Nat.mul_le_mul_right _ hD
    _ = D*16*n^5 := by rw [mul_assoc (D*16),← pow_succ']
    _ ≤ _ := by
      rw [mul_pow,← mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by decide))

theorem outside_thirteen (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3))
    (hex : ∃ t : ℕ, t < 8 ∧ 4 ≤ (largeMarks n j t).card) (hs : S.card ≤ 13) :
    n^1071908 < (∏ p ∈ (primes n).filter (fun p => (n%p,j%p) ∉ S), top n 8 p)^1000000 := by
  by_contra! h
  apply (high_four_weight hij hj hbad h).not_ge
  exact (prod_filter_mul_prod_filter_not (primes n) (fun p => (n%p,j%p) ∈ S) (top n 8)).symm.le.trans
    (Nat.mul_le_mul_right _ (thirteen_mass hij hj hbad hr hex hs))

end Erdos699.Peaks.Eight.Quartic025
