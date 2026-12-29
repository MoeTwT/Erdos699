module

public import Erdos699.EightMoreMass
public import Erdos699.EightSoloPrimeStrongCount
import all Erdos699.EightLineCoverSmall
import all Erdos699.EightLineCoverLoss
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Counting only the weak labels on a chosen set of rows

For rows outside the set, charge the whole numerator factor. On the
selected rows, a label occupied by a strong mark costs no weak factor.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint
open Finset Slots PairMass Solo ShortSpan

set_option Elab.async false
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 1000000000

variable {n j : ℕ}

private theorem product_gap {a M T : ℕ} (ha : 1 < a) (hn : a^500000000 ≤ n)
    (hm : 0 < M) (ht : 0 < T) (hu : M^1000000 ≤ n^2885153)
    (h : n^8 ≤ a^24 * (M*T)) : n^5114846 < T^1000000 := by
  have hc : (a^24)^1000000 < n := by
    rw [← pow_mul]
    exact (Nat.pow_lt_pow_right ha (by decide : 24*1000000 < 500000000)).trans_le hn
  have hl := Nat.pow_le_pow_left h 1000000
  rw [mul_pow,mul_pow] at hl
  by_contra! hle
  apply (hl.trans_lt (Nat.mul_lt_mul_of_pos_right hc
    (Nat.mul_pos (pow_pos hm _) (pow_pos ht _)))).not_ge
  apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul hu hle)).trans
  rw [← pow_add, ← pow_succ', ← pow_mul]

private theorem product_lower (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) :
    n^5114846 < (∏ p ∈ primes n, top n 8 p)^1000000 := by
  let T := ∏ p ∈ primes n, top n 8 p
  have ht : 0 < T := prod_pos fun _ hp => pow_pos (PairMass.mem hp).1.pos _
  have h8 : n^8 ≤ 2^24 * n.choose 8 := calc
    _ ≤ (2*(n+1-8))^8 := Nat.pow_le_pow_left (by omega) _
    _ ≤ (2^8 * (8:ℕ).factorial) * n.choose 8 := by
      rw [mul_pow, mul_assoc, ← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.mul_le_mul_left _ (Nat.pow_sub_le_descFactorial n 8)
    _ ≤ _ := Nat.mul_le_mul_right _ (by decide)
  have hn := PeakBoundary.triple_large hij hj hbad hr
  have hu := PeakBoundary.tall_mass hij hj hbad hn
  exact product_gap (by decide) hn (mass_pos n 8) ht hu (h8.trans (Nat.mul_le_mul_left _
    (Nat.le_of_dvd (Nat.mul_pos (mass_pos n 8) ht)
      (LineCover.choose_mass (by clear * - hij hj; omega)))))

private def weakRows (n j : ℕ) (R : Finset ℕ) :=
  ∏ t ∈ R, ∏ s ∈ range (t+1), weakFactor n j t s

private theorem weak_rows_le (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    {R : Finset ℕ} (hR : R ⊆ range 8) {w : ℕ}
    (hw : ∑ t ∈ R, (t+1) ≤ (∑ t ∈ R, (strongMarks n j t).card) + w) :
    weakRows n j R ^ 1000000 ≤ n^(1997*w) := by
  let W := fun t => range (t+1) \ strongMarks n j t
  have hcard : ∑ t ∈ R, (W t).card ≤ w := by
    apply Nat.le_of_add_le_add_right (b:=∑ t ∈ R, (strongMarks n j t).card)
    rw [← sum_add_distrib, Nat.add_comm w]
    refine le_trans (le_of_eq (sum_congr rfl ?_)) hw
    intro t ht
    refine (card_sdiff_add_card_eq_card ?_).trans (card_range _)
    exact fun s hs => mem_range.mpr (Nat.lt_succ_of_le
      (Quartic025.mark_le hij hj hbad (mem_range.mp (hR ht)) (mem_filter.mp hs).1))
  have hn : 0 < n := by omega
  apply le_trans _ (Nat.pow_le_pow_right hn (Nat.mul_le_mul_left 1997 hcard))
  rw [weakRows, ← prod_pow, Finset.mul_sum, ← prod_pow_eq_pow_sum]
  apply prod_le_prod
  intro t _
  have he : ∏ s ∈ W t, weakFactor n j t s = ∏ s ∈ range (t+1), weakFactor n j t s := by
    apply prod_subset sdiff_subset
    intro s hs h
    have hm : s ∈ strongMarks n j t := by
      by_contra hne
      exact h (mem_sdiff.mpr ⟨hs,hne⟩)
    exact ite_eq_right (mem_filter.mp hm).2.not_ge
  rw [← he, ← prod_pow, pow_mul, ← prod_const]
  apply prod_le_prod
  intro s _
  unfold weakFactor
  dsimp only
  split
  · assumption
  rw [one_pow]
  exact Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ hn.ne')

theorem strong_rows_weight (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) {R : Finset ℕ} (hR : R ⊆ range 8) {w e : ℕ}
    (hw : ∑ t ∈ R, (t+1) ≤ (∑ t ∈ R, (strongMarks n j t).card) + w)
    (he : 1997*w + e ≤ 5114846)
    {Z : ℕ} (hz : 0 < Z) (ho : ∀ t < 8, t ∉ R → n-t ∣ Z)
    (hi : ∀ t ∈ R, ∀ s ∈ strongMarks n j t, Nat.gcd (n-t) (j-s) ∣ Z) :
    n^e < Z^1000000 := by
  have hd : (∏ p ∈ primes n, top n 8 p) ∣ weakRows n j R * Z := by
    apply LineCover.charge (Subset.refl _)
    intro p hm
    obtain ⟨ht,hs,hn,hy,_⟩ := point hij hj hbad hm
    by_cases h : n%p ∈ R
    · apply (Nat.dvd_gcd hn hy).trans
      by_cases hl : (Nat.gcd (n-n%p) (j-j%p))^1000000 ≤ n^1997
      · apply dvd_mul_of_dvd_left
        have heq : Nat.gcd (n-n%p) (j-j%p) = weakFactor n j (n%p) (j%p) :=
          (ite_eq_left hl).symm
        rw [heq]
        exact (dvd_prod_of_mem (weakFactor n j (n%p)) (mem_range.mpr (by omega))).trans
          (dvd_prod_of_mem (fun t => ∏ s ∈ range (t+1), weakFactor n j t s) h)
      have hmk : j%p ∈ marks n j (n%p) := by
        obtain ⟨hpr,h8,_⟩ := PairMass.mem hm
        exact mem_image.mpr ⟨p,mem_filter.mpr
          ⟨Nat.mem_primeFactors.mpr ⟨hpr,Nat.dvd_sub_mod n,by omega⟩,h8⟩,rfl⟩
      exact dvd_mul_of_dvd_right (hi _ h _ (mem_filter.mpr ⟨hmk,lt_of_not_ge hl⟩)) _
    exact dvd_mul_of_dvd_right (hn.trans (ho _ ht h)) _
  have hp : 0 < weakRows n j R := by
    apply prod_pos
    intro t ht
    have ht' := mem_range.mp (hR ht)
    apply prod_pos
    intro s _
    unfold weakFactor
    dsimp only
    split
    · exact Nat.gcd_pos_of_pos_left _ (by omega)
    exact Nat.zero_lt_one
  have h := Nat.pow_le_pow_left (Nat.le_of_dvd (Nat.mul_pos hp hz) hd) 1000000
  rw [mul_pow] at h
  by_contra! hle
  apply (product_lower hij hj hbad hr).not_ge
  apply (h.trans (Nat.mul_le_mul (weak_rows_le hij hj hbad hR hw) hle)).trans
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by omega) he

end Erdos699.Peaks.Eight.Quint
