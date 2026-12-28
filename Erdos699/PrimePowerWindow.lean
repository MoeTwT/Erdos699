module

public import Erdos699.OmaDigits

/-!
# Common powers from consecutive carries

The prime window discussed in TheJustinSunPrize/awards#5094 and in
`E699B3.window` is the case b = 0, e = 1. The proof below counts every
carry between two levels, following the digit test in `OmaDigits`.
-/

@[expose] public section

namespace Erdos699

/-- If the last i entries of row n contain a multiple of p^e, every
coefficient from index i through j gets a carry at each level b < r ≤ e,
provided j < p^(b+1). -/
theorem common_prime_power_band {n i j p b e : ℕ} (hp : p.Prime)
    (hij : i ≤ j) (hj : j ≤ n) (hcut : j < p ^ (b + 1)) (hw : n % p ^ e < i) :
    p ^ (e - b) ∣ Nat.gcd (n.choose i) (n.choose j) := by
  have band (k : ℕ) (hik : i ≤ k) (hkj : k ≤ j) : p ^ (e - b) ∣ n.choose k := by
    have hk := hkj.trans hj
    apply (hp.pow_dvd_iff_le_factorization (Nat.choose_pos hk).ne').mpr
    rw [Nat.factorization_choose hp hk (b := max e (Nat.log p n) + 1) (by omega)]
    refine le_trans (show e - b ≤ (Finset.Ico (b+1) (e+1)).card by
      rw [Nat.card_Ico]; omega) (Finset.card_le_card ?_)
    intro r hr
    obtain ⟨hl, hu⟩ := Finset.mem_Ico.mp hr
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
    have hkr : k < p ^ r :=
      (hkj.trans_lt hcut).trans_le (Nat.pow_le_pow_right hp.pos hl)
    have hd : n % p ^ r < k % p ^ r := by
      rw [Nat.mod_eq_of_lt hkr, ← Nat.mod_mod_of_dvd n (pow_dvd_pow p (by omega : r ≤ e))]
      exact (Nat.mod_le _ _).trans_lt (hw.trans_le hik)
    by_contra! h
    have heq := Nat.add_mod k (n-k) (p ^ r)
    rw [Nat.add_sub_of_le hk, Nat.mod_eq_of_lt h] at heq
    exact (Nat.not_le_of_lt hd) (heq ▸ Nat.le_add_right _ _)
  exact Nat.dvd_gcd (band i le_rfl hij) (band j hij le_rfl)

/-- A prime at least i suffices if one of its powers is above j and
divides an integer in (n-i,n]. The prime itself may be at most j. -/
theorem common_prime_power_window {n i j p e t : ℕ} (hp : p.Prime)
    (hip : i ≤ p) (hij : i ≤ j) (hj : j ≤ n) (ht : t < i)
    (hcut : j < p ^ (e + 1)) (hd : p ^ (e + 1) ∣ n - t) :
    ∃ q : ℕ, q.Prime ∧ i ≤ q ∧ q ∣ Nat.gcd (n.choose i) (n.choose j) := by
  have hw : n % p ^ (e + 1) < i := by
    calc
      _ = ((n - t) + t) % p ^ (e + 1) := by rw [Nat.sub_add_cancel (by omega : t ≤ n)]
      _ = t % p ^ (e + 1) := by rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, zero_add, Nat.mod_mod]
      _ < i := (Nat.mod_le _ _).trans_lt ht
  exact ⟨p, hp, hip, by simpa using common_prime_power_band hp hij hj hcut hw⟩

end Erdos699
