module

public import Erdos699.RowComparison

/-!
# A quantitative gap around one third

Replace each factor 3(j−s) by its difference from n−t. The differences
are nonzero provided 3 does not divide n−t. Their product is congruent
to 3^k times the original falling factorial.
-/

@[expose] public section
namespace Erdos699

private theorem third_abs {n j t k : ℕ} (ht : t ≤ n) (hk : k+1 ≤ t+1) (hj : k+1 ≤ j) :
    (3 * ((j-k : ℕ) : ℤ) - ((n-t : ℕ) : ℤ)).natAbs ≤ Nat.dist (3*j) n + 2*t := by
  unfold Nat.dist
  omega

private theorem third_product {n j t m : ℕ} (ht : t ≤ n)
    (hd : m ∣ n-t) (h3 : ¬ 3 ∣ n-t) (k : ℕ) (hk : k ≤ t+1) (hj : k ≤ j) :
    ∃ z : ℤ, z ≡ 3^k * (j.descFactorial k : ℤ) [ZMOD (m:ℤ)] ∧ z ≠ 0 ∧
      z.natAbs ≤ (Nat.dist (3*j) n + 2*t)^k := by
  induction k with
  | zero => exact ⟨1, by simp, one_ne_zero, by simp⟩
  | succ k ih =>
    obtain ⟨z,hz,hne,hle⟩ := ih (by omega) (by omega)
    let u : ℤ := 3 * ((j-k : ℕ) : ℤ) - ((n-t : ℕ) : ℤ)
    have hu : u ≡ 3 * ((j-k : ℕ) : ℤ) [ZMOD (m:ℤ)] := by
      rw [Int.modEq_iff_dvd]
      dsimp [u]
      rw [sub_sub_cancel]
      exact_mod_cast hd
    have hnu : u ≠ 0 := by dsimp [u]; omega
    have hbu : u.natAbs ≤ Nat.dist (3*j) n + 2*t :=
      third_abs ht hk hj
    refine ⟨u*z, ?_, mul_ne_zero hnu hne, ?_⟩
    · rw [Nat.descFactorial_succ, Nat.cast_mul, pow_succ,
        show (3:ℤ)^k * 3 * (↑(j-k) * ↑(j.descFactorial k)) =
          3 * ↑(j-k) * (3^k * ↑(j.descFactorial k)) by ring]
      exact hu.mul hz
    · rw [Int.natAbs_mul, pow_succ']
      exact Nat.mul_le_mul hbu hle

theorem third_transfer_bound {n i j t m : ℕ} (ht : t < i) (hij : i ≤ j) (hj : j ≤ n/2)
    (hd : m ∣ n-t) (h3 : ¬ 3 ∣ n-t) (hpr : ∀ q : ℕ, q.Prime → q ∣ m → i < q)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j)) :
    m ≤ (Nat.dist (3*j) n + 2*t)^(t+1) := by
  have h := (transfer_shift_both ht hij hj hd hpr hbad).1
  have hu : m ∣ j.descFactorial (t+1) := by
    rw [Nat.descFactorial_eq_factorial_mul_choose]
    exact dvd_mul_of_dvd_right h _
  obtain ⟨z,hz,hne,hle⟩ := third_product (by omega : t ≤ n) hd h3 (t+1) le_rfl (by omega : t+1 ≤ j)
  have hv : (m:ℤ) ∣ z := by
    apply Int.modEq_zero_iff_dvd.mp
    exact hz.trans (dvd_mul_of_dvd_right (show (m:ℤ) ∣ (j.descFactorial (t+1):ℤ)
      by exact_mod_cast hu) _).modEq_zero_int
  have hw : m ∣ z.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr hv
  exact (Nat.le_of_dvd (Int.natAbs_pos.mpr hne) hw).trans hle

theorem quartic_third_distance {n j : ℕ} (hij : 4 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 4 ≤ p ∧ p ∣ Nat.gcd (n.choose 4) (n.choose j)) :
    n-3 ≤ (Nat.dist (3*j) n + 6)^4 := by
  obtain ⟨t,ht,h2,h3⟩ : ∃ t : ℕ, t < 4 ∧ ¬2 ∣ n-t ∧ ¬3 ∣ n-t := by
    by_cases h : n % 6 = 0
    · exact ⟨1, by omega⟩
    by_cases h' : n % 6 = 5
    · exact ⟨0, by omega⟩
    exact ⟨n%6-1, by omega⟩
  have hpr : ∀ q : ℕ, q.Prime → q ∣ n-t → 4 < q := by
    intro q hq hd
    by_contra! h
    interval_cases q <;> norm_num at hq <;> contradiction
  have hb := third_transfer_bound ht hij.le hj (dvd_refl _) h3 hpr hbad
  exact (show n-3 ≤ n-t by omega).trans (hb.trans
    ((Nat.pow_le_pow_left (by omega : Nat.dist (3*j) n + 2*t ≤ Nat.dist (3*j) n + 6) _).trans
      (Nat.pow_le_pow_right (by omega) ht)))

end Erdos699
