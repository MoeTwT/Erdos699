/-
Adapted from @sezryo, Open Math Agents, Apache-2.0.
https://github.com/lefttosolve2/open-math-agents/blob/b94a8971a5434f521fdcedac635795a4a26832a1/reductions/Erdos699.erdos_699.R3.H2.R2.lean
The change is to truncate each prime's Kummer sum at its own upper
bound for the prime powers exhibiting carries in the first column.
See LICENSES/OpenMathAgents-NOTICE.txt.
-/
module

public import Erdos699.OmaThirtyFive

@[expose] public section

namespace Erdos699.PowerSieve
open Finset E699Whole

private lemma clipped_gain_count {n i j p K m : ℕ} (hp : p.Prime) (hij : i < j) (hj : 2*j ≤ n)
    (hK : K < i) (hm : m + i ≤ 3*K+1)
    (T : ℕ) (ht : T ≤ n)
    (hstop : ∀ d, 1 ≤ d → p^d ≤ i%p^d + (n-i)%p^d → p^d ≤ T)
    (f g : ℕ → ℕ) (hf : ∀ q, f q ≤ m)
    (hf' : ∀ q, 1 < q → i%q ≠ 0 →
      f q ≤ K/q * (3*(q-1)-(q-1+i%q)) + (3*(K%q)-(q-1+i%q)))
    (hg : p < i → g p ≤ ∑ d ∈ Ico 1 (Nat.log p T+1), f (p^d))
    (hbad : ¬ ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j)) :
    m * (n.choose i).factorization p + (if p < i then g p else 0) ≤
      (∏ k ∈ range (K+1), j.choose k).factorization p +
      (∏ k ∈ range (K+1), (n-j).choose k).factorization p +
      (∏ k ∈ range (K+1), (n-i+k).choose k).factorization p +
      (if p < i then m * Nat.log p T else 0) := by
  have hin : i ≤ n := by omega
  have hn : j ≤ n := by omega
  have hbd : i ≤ p → p ∣ n.choose i → ¬p ∣ n.choose j :=
    fun hpi hi h => hbad ⟨p,hp,hpi,Nat.dvd_gcd hi h⟩
  have hsub : Ico 1 (Nat.log p T+1) ⊆ Ico 1 (Nat.log p n+1) := by
    intro d hd
    have := Nat.log_mono_right (b := p) ht
    simp only [mem_Ico] at hd ⊢
    omega
  have hcount : (n.choose i).factorization p =
      (Ico 1 (Nat.log p T+1) |>.filter (fun d => p^d ≤ i%p^d + (n-i)%p^d)).card := by
    rw [Nat.factorization_choose hp hin (Nat.lt_succ_self (Nat.log p n))]
    congr 1
    ext d
    simp only [mem_filter, mem_Ico]
    constructor
    · rintro ⟨⟨hd, _⟩, hc⟩
      exact ⟨⟨hd, Nat.lt_succ_of_le (Nat.le_log_of_pow_le hp.one_lt (hstop d hd hc))⟩, hc⟩
    · rintro ⟨hd,hc⟩
      exact ⟨mem_Ico.mp (hsub (mem_Ico.mpr hd)), hc⟩
  have h := sum_le_sum (s := Ico 1 (Nat.log p T+1)) (fun d hd =>
    digit_gain hp (mem_Ico.mp hd).1 hij.le hn hK hm f hf hf' hbd)
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum,
    ← card_filter, ← hcount,
    sum_const, Nat.card_Ico, Nat.add_sub_cancel, smul_eq_mul] at h
  have ha := (sum_le_sum_of_subset hsub).trans (fixed_block (K := K) hp (by omega) hn)
  have hb := (sum_le_sum_of_subset hsub).trans (fixed_block (K := K) hp (by omega) (Nat.sub_le n j))
  have hc := (sum_le_sum_of_subset hsub).trans (rising_block (K := K) hp (by omega) hin)
  have hle := Nat.add_le_add (Nat.add_le_add ha hb) hc
  by_cases hpi : p < i
  · simp only [ite_eq_left hpi] at h ⊢
    rw [Nat.mul_comm (Nat.log p T)] at h
    exact (Nat.add_le_add_left (hg hpi) _).trans (h.trans (Nat.add_le_add_right hle _))
  simp only [ite_eq_right hpi, sum_const_zero, Nat.mul_zero, Nat.add_zero] at h ⊢
  exact h.trans hle

lemma clipped_factorial_gain {n i j K m A : ℕ} (hij : i < j) (hj : 2*j ≤ n)
    (hK : K < i) (hm : m + i ≤ 3*K+1) (hA : 2*A = K*(K+1))
    (T : ℕ → ℕ) (ht : ∀ p, T p ≤ n)
    (hstop : ∀ p : ℕ, p.Prime → ∀ d, 1 ≤ d → p^d ≤ i%p^d + (n-i)%p^d → p^d ≤ T p)
    (f g : ℕ → ℕ) (hf : ∀ q, f q ≤ m)
    (hf' : ∀ q, 1 < q → i%q ≠ 0 →
      f q ≤ K/q * (3*(q-1)-(q-1+i%q)) + (3*(K%q)-(q-1+i%q)))
    (hg : ∀ p : ℕ, p.Prime → p < i → g p ≤ ∑ d ∈ Ico 1 (Nat.log p (T p)+1), f (p^d))
    (hbad : ¬ ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j)) :
    (n.choose i ^ m * (∏ p ∈ (range i).filter Nat.Prime, p ^ g p)) *
      (K.superFactorial ^ 3 * 4 ^ A) ≤
      (n ^ 3) ^ A * (∏ p ∈ (range i).filter Nat.Prime, p ^ Nat.log p (T p)) ^ m := by
  let P := (range i).filter Nat.Prime
  let W := K.superFactorial
  let L := ∏ p ∈ P, p ^ Nat.log p (T p)
  let B := ∏ p ∈ P, p ^ g p
  let X := ∏ k ∈ range (K+1), j.choose k
  let Y := ∏ k ∈ range (K+1), (n-j).choose k
  let Z := ∏ k ∈ range (K+1), (n-i+k).choose k
  have hP : ∀ p ∈ P, p.Prime := fun _ hp => (mem_filter.mp hp).2
  have hL : 0 < L := prod_pos fun p hp => pow_pos (hP p hp).pos _
  have hB : 0 < B := prod_pos fun p hp => pow_pos (hP p hp).pos _
  have hX : 0 < X := block_pos_k (x := fun _ => j) (by intro k hk; omega)
  have hY : 0 < Y := block_pos_k (x := fun _ => n-j) (by intro k hk; omega)
  have hZ : 0 < Z := block_pos_k (x := fun k => n-i+k) (by intro k hk; omega)
  have hC := Nat.choose_pos (by omega : i ≤ n)
  have hle : n.choose i ^ m * B ≤ X*Y*Z * L ^ m := by
    apply Nat.le_of_dvd (by positivity)
    apply (Nat.factorization_prime_le_iff_dvd (by positivity : n.choose i ^ m * B ≠ 0)
      (by positivity : X * Y * Z * L ^ m ≠ 0)).mp
    intro p hp
    rw [Nat.factorization_mul (by positivity : n.choose i ^ m ≠ 0) hB.ne',
      Nat.factorization_mul (by positivity : X*Y*Z ≠ 0) (by positivity : L ^ m ≠ 0),
      Nat.factorization_mul (by positivity : X*Y ≠ 0) hZ.ne',
      Nat.factorization_mul hX.ne' hY.ne', Nat.factorization_pow, Nat.factorization_pow]
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
    have h := clipped_gain_count hp hij hj hK hm (T p) (ht p) (hstop p hp) f g hf hf' (hg p hp) hbad
    unfold B L
    rw [prime_product_factorization _ hP, prime_product_factorization _ hP]
    simp only [P, mem_filter, mem_range, hp, and_true, mul_ite, Nat.mul_zero]
    exact h
  have ha : W*X ≤ j ^ A := block_bound_k (x := fun _ => j) hA (fun _ _ => le_rfl)
  have hb : W*Y ≤ (n-j) ^ A := block_bound_k (x := fun _ => n-j) hA (fun _ _ => le_rfl)
  have hc : W*Z ≤ n ^ A := block_bound_k (x := fun k => n-i+k) hA (by intro k hk; omega)
  have hquad : j * (n-j) * n * 4 ≤ n ^ 3 := by
    have hsq : j * (n-j) * 4 ≤ n^2 := by
      obtain ⟨z, hz⟩ := Nat.exists_eq_add_of_le hj
      rw [show n-j = j+z by omega, hz]
      nlinarith [Nat.zero_le (z^2)]
    nlinarith only [Nat.mul_le_mul_right n hsq]
  have hv : X*Y*Z * (W^3 * 4^A) ≤ (n^3)^A := by
    calc
      _ = (W*X)*(W*Y)*(W*Z)*4^A := by ring
      _ ≤ j^A * (n-j)^A * n^A * 4^A :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc)
      _ = (j * (n-j) * n * 4)^A := by rw [mul_pow, mul_pow, mul_pow]
      _ ≤ _ := Nat.pow_le_pow_left hquad _
  apply (Nat.mul_le_mul_right _ hle).trans
  rw [Nat.mul_right_comm]
  exact Nat.mul_le_mul_right _ hv

end Erdos699.PowerSieve
