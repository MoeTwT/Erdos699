module

public import Erdos699.LargeIndex

/-!
# Effective row bound for i ≥ 122, and finiteness including varying i

The finite prime counts below are the base of an induction. Each further
209 positions add at most φ(210) = 48 primes. No row search is involved.
-/

@[expose] public section
namespace Erdos699

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem initial_counts {i : ℕ} (hi : 122 ≤ i) (hu : i ≤ 418) :
    4 * i.primeCounting + 2 ≤ i := by
  by_cases h126 : i ≤ 126
  · have h := (Nat.monotone_primeCounting h126).trans_eq
      (show Nat.primeCounting 126 = 30 by decide +kernel)
    omega
  by_cases h130 : i ≤ 130
  · have h := (Nat.monotone_primeCounting h130).trans_eq
      (show Nat.primeCounting 130 = 31 by decide +kernel)
    omega
  by_cases h136 : i ≤ 136
  · have h := (Nat.monotone_primeCounting h136).trans_eq
      (show Nat.primeCounting 136 = 32 by decide +kernel)
    omega
  by_cases h138 : i ≤ 138
  · have h := (Nat.monotone_primeCounting h138).trans_eq
      (show Nat.primeCounting 138 = 33 by decide +kernel)
    omega
  by_cases h148 : i ≤ 148
  · have h := (Nat.monotone_primeCounting h148).trans_eq
      (show Nat.primeCounting 148 = 34 by decide +kernel)
    omega
  by_cases h156 : i ≤ 156
  · have h := (Nat.monotone_primeCounting h156).trans_eq
      (show Nat.primeCounting 156 = 36 by decide +kernel)
    omega
  by_cases h166 : i ≤ 166
  · have h := (Nat.monotone_primeCounting h166).trans_eq
      (show Nat.primeCounting 166 = 38 by decide +kernel)
    omega
  by_cases h180 : i ≤ 180
  · have h := (Nat.monotone_primeCounting h180).trans_eq
      (show Nat.primeCounting 180 = 41 by decide +kernel)
    omega
  by_cases h196 : i ≤ 196
  · have h := (Nat.monotone_primeCounting h196).trans_eq
      (show Nat.primeCounting 196 = 44 by decide +kernel)
    omega
  by_cases h226 : i ≤ 226
  · have h := (Nat.monotone_primeCounting h226).trans_eq
      (show Nat.primeCounting 226 = 48 by decide +kernel)
    omega
  by_cases h268 : i ≤ 268
  · have h := (Nat.monotone_primeCounting h268).trans_eq
      (show Nat.primeCounting 268 = 56 by decide +kernel)
    omega
  by_cases h330 : i ≤ 330
  · have h := (Nat.monotone_primeCounting h330).trans_eq
      (show Nat.primeCounting 330 = 66 by decide +kernel)
    omega
  have h := (Nat.monotone_primeCounting hu).trans_eq
      (show Nat.primeCounting 418 = 80 by decide +kernel)
  omega

/-- An elementary uniform estimate, including the base cases in the kernel. -/
theorem prime_count_quarter (i : ℕ) (hi : 122 ≤ i) : 4 * i.primeCounting + 2 ≤ i := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_cases hu : i ≤ 418
    · exact initial_counts hi hu
    have hind := ih (i - 209) (by omega) (by omega)
    have hg := Nat.primeCounting_add_le (a := 210) (k := i - 209)
      (by decide) (by omega) 209
    rw [Nat.sub_add_cancel (by omega : 209 ≤ i),
      show Nat.totient 210 = 48 by decide +kernel] at hg
    omega

/-- For each i ≥ 122 the possible exceptions to the strict conclusion have
an explicit height bound. The exponent on the left is always positive. -/
theorem effective_row_bound {n i j : ℕ} (hi : 122 ≤ i) (hij : i < j) (hj : j ≤ n / 2)
    (hbad : ¬ ∃ p : ℕ, p.Prime ∧ i < p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j)) :
    n ≤ n ^ (i / 2 - 2 * i.primeCounting) ∧
    n ^ (i / 2 - 2 * i.primeCounting) ≤ (i / 2) ^ (i / 2) := by
  have hn : 0 < n := by omega
  have hπ := prime_count_quarter i hi
  have hA := split_bound_strict (k := i / 2) hij hj (by omega) hbad
  have h := choose_mul_pow_le (n := n) (i := i / 2) (j := i / 2) (by omega)
  rw [Nat.choose_self, one_mul] at h
  constructor
  · exact Nat.le_self_pow (by omega) _
  · refine Nat.le_of_mul_le_mul_left ?_ (show 0 < n ^ (2 * i.primeCounting) from Nat.pow_pos hn)
    rw [← pow_add, Nat.add_sub_of_le (by omega : 2 * i.primeCounting ≤ i / 2)]
    exact h.trans (Nat.mul_le_mul_right _ hA)

/-- Even as i varies over [122,∞), only finitely many rows can be exceptional
for the strict conclusion. The uniform threshold here is noncomputable. -/
theorem eventual_rows_from_122 :
    ∃ N : ℕ, ∀ n i j : ℕ, N < n → 122 ≤ i → i < j → j ≤ n / 2 →
      ∃ p : ℕ, p.Prime ∧ i < p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) := by
  obtain ⟨I, hI⟩ := large_index_strict
  refine ⟨(I + 1) ^ I, ?_⟩
  intro n i j hn hi hij hj
  by_cases h : I ≤ i
  · exact hI n i j h (by omega) hij hj
  by_contra hbad
  obtain ⟨h₁, h₂⟩ := effective_row_bound hi hij hj hbad
  apply hn.not_ge
  calc
    n ≤ (i / 2) ^ (i / 2) := h₁.trans h₂
    _ ≤ (I + 1) ^ (i / 2) := Nat.pow_le_pow_left (by omega) _
    _ ≤ (I + 1) ^ I := Nat.pow_le_pow_right (by omega) (by omega)

end Erdos699
