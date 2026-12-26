module

public import Erdos699.SevenPrimeMass

/-!
# Bounding the cost of cutting off a prime-power sum

Every prime power strictly above the upper half contributes a carry to
the central binomial coefficient. Iterating gives lcm(1,…,n) ≤ 4^n.
-/

@[expose] public section
namespace Erdos699.Seven.Analytic
open Finset

private theorem split_lcm (a b : ℕ) (hab : a ≤ b) :
    Nat.lcmUpto (a+b) ∣ Nat.lcmUpto b * (a+b).choose a := by
  have h := Nat.choose_pos (by omega : a ≤ a+b)
  apply (Nat.factorization_prime_le_iff_dvd (Nat.lcmUpto_ne_zero _)
    (mul_ne_zero (Nat.lcmUpto_ne_zero _) h.ne')).mp
  intro p hp
  rw [Nat.factorization_lcmUpto _ hp,
    Nat.factorization_mul (Nat.lcmUpto_ne_zero _) h.ne',
    add_apply, Nat.factorization_lcmUpto _ hp]
  let k := Nat.log p (a+b)
  by_cases hh : k ≤ Nat.log p b
  · exact hh.trans (Nat.le_add_right _ _)
  have hk : 0 < k := by omega
  have hn : 0 < a+b := by
    by_contra! hc
    simp [k,show a+b=0 by omega] at hk
  have hup : p^k ≤ a+b := Nat.pow_log_le_self p hn.ne'
  have hlo : b < p^k := by
    by_cases hb : b = 0
    · omega
    exact (Nat.log_lt_iff_lt_pow hp.one_lt hb).mp (by omega)
  have hl : k ≤ Nat.log p b + 1 := by
    have h₀ : p^(k-1) ≤ b := by
      have h₁ := Nat.mul_le_mul_right (p^(k-1)) hp.two_le
      rw [← pow_succ', Nat.sub_add_cancel hk] at h₁
      omega
    have hb : b ≠ 0 := (lt_of_lt_of_le (pow_pos hp.pos _) h₀).ne'
    have := Nat.le_log_of_pow_le hp.one_lt h₀
    omega
  rw [Nat.factorization_choose hp (by omega : a ≤ a+b) (by omega : k < k+1)]
  have hmem : k ∈ (Ico 1 (k+1)).filter (fun i =>
      p^i ≤ a%p^i + (a+b-a)%p^i) := by
    rw [mem_filter, mem_Ico, Nat.add_sub_cancel_left, Nat.mod_eq_of_lt hlo,
      Nat.mod_eq_of_lt (hab.trans_lt hlo)]
    omega
  have := card_pos.mpr ⟨k,hmem⟩
  exact hl.trans (Nat.add_le_add_left this _)

theorem lcm_upper (n : ℕ) : Nat.lcmUpto n ≤ 4^n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n ≤ 1
    · interval_cases n <;> simp [Nat.lcmUpto]
    let a := n/2
    let b := n-a
    have he : n = a+b := by unfold b a; omega
    have hb := ih b (by unfold b a; omega)
    have h₀ : 1 ≤ n := by omega
    have hu : n.choose a ≤ 4^a := by
      have hu := Nat.choose_succ_le_two_pow (n-1) a
      rw [Nat.sub_add_cancel h₀] at hu
      rw [show (4:ℕ) = 2^2 by decide, ← pow_mul]
      exact hu.trans (Nat.pow_le_pow_right (by decide) (by unfold a; omega))
    rw [he, pow_add, Nat.mul_comm]
    rw [he] at hu
    exact (Nat.le_of_dvd (Nat.mul_pos (Nat.lcmUpto_pos _) (Nat.choose_pos (by omega)))
      (split_lcm a b (by unfold a b; omega))).trans (Nat.mul_le_mul hb hu)

theorem cut_cost {N v : ℕ} (hv : v ≤ N) :
    mass N (fun q => if q ≤ v then 1 else 0) ≤ 2*v*Real.log 2 := by
  rw [mass_cut hv]
  have h := Real.log_le_log (by exact_mod_cast Nat.lcmUpto_pos v :
    0 < (Nat.lcmUpto v : ℝ)) (show (Nat.lcmUpto v : ℝ) ≤ 4^v by exact_mod_cast lcm_upper v)
  rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow, Real.log_pow] at h
  push_cast at h
  linarith only [h]

end Erdos699.Seven.Analytic
