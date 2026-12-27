module

public import Erdos699.EightFourMass
public import Erdos699.SevenSharp39
public import Mathlib.Data.Nat.Sqrt

/-!
# From the four-pole numerator to prime-power mass

The factorial argument may use a multiple of the total multiplicity.
Only primes between the row count and the total multiplicity contribute
to the first powers. Every higher power costs at most the row count, and
the number of these powers is bounded by twice the number below the
square root.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.FourPoint.Floor
open Erdos699.Seven.Analytic Finset Real

set_option Elab.async false
set_option maxHeartbeats 2600000

def hit (m : Fin 4 → ℕ) (S k q : ℕ) : ℕ :=
  if k < q ∧ q ≤ S then best m q k else 0

theorem hit_le (m : Fin 4 → ℕ) (S k q : ℕ) : hit m S k q ≤ k := by
  unfold hit
  split
  · apply Finset.sup_le
    intro J _
    exact le_trans (min_le_left _ _) (Nat.sub_le _ _)
  · exact Nat.zero_le _

private theorem powers_le {m : Fin 4 → ℕ} {S k N p : ℕ} (hp : p.Prime)
    (hS : 0 < S) (hN : S ≤ N) :
    ∑ i ∈ Ico 1 (N+2), hit m S k (p^i) ≤ hit m S k p +
      2*k * ∑ i ∈ Ico 1 (N+2), if p^i ≤ S.sqrt then (1:ℕ) else 0 := by
  have h₁ : (Ico 1 (N+2)).filter (fun i => 2 ≤ i ∧ p^i ≤ S) =
      Icc 2 (Nat.log p S) := by
    ext i
    rw [mem_filter, mem_Ico, mem_Icc, ← Nat.le_log_iff_pow_le hp.one_lt hS.ne']
    have := Nat.log_le_self p S
    omega
  have hs := Nat.sqrt_pos.mpr hS
  have h₂ : (Ico 1 (N+2)).filter (fun i => p^i ≤ S.sqrt) =
      Icc 1 (Nat.log p S.sqrt) := by
    ext i
    rw [mem_filter, mem_Ico, mem_Icc, ← Nat.le_log_iff_pow_le hp.one_lt hs.ne']
    have := Nat.log_le_self p S.sqrt
    have := Nat.sqrt_le_self S
    omega
  have h₃ : Nat.log p S < (Nat.log p S.sqrt + 1) * 2 := by
    apply Nat.log_lt_of_lt_pow hS.ne'
    rw [pow_mul]
    exact Nat.sqrt_lt'.mp (Nat.lt_pow_succ_log_self hp.one_lt _)
  have h : ∀ i ∈ Ico 1 (N+2), hit m S k (p^i) ≤
      (if i = 1 then hit m S k p else 0) + (if 2 ≤ i ∧ p^i ≤ S then k else 0) := by
    intro i hi
    by_cases he : i = 1
    · subst i
      simp
    have hi' : 2 ≤ i := by have := (mem_Ico.mp hi).1; omega
    by_cases hle : p^i ≤ S
    · simpa [he, hi', hle] using hit_le m S k (p^i)
    · simp [hit, he, hle]
  refine (sum_le_sum h).trans ?_
  rw [sum_add_distrib, sum_ite_eq', ite_eq_left (by simp), ← sum_filter, h₁,
    ← sum_filter, h₂, sum_const, sum_const, smul_eq_mul, smul_eq_mul, mul_one,
    Nat.card_Icc, Nat.card_Icc]
  apply Nat.add_le_add_left
  calc
    _ ≤ 2 * Nat.log p S.sqrt * k := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by rw [Nat.add_sub_cancel]; ring

private theorem first_bound {m : Fin 4 → ℕ} {S k N A : ℕ}
    (hk : 9 ≤ k) (ha : 0 < A)
    (hprod : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ 9 < p) →
      (∏ p ∈ s, p^(best m p k)) ≤ A * (∏ p ∈ s, p)^2) :
    ∑ p ∈ N.primesLE, (hit m S k p : ℝ) * log p ≤
      log (A:ℝ) + 2 * log (Nat.lcmUpto S : ℝ) := by
  let s := N.primesLE.filter (fun p => k < p ∧ p ≤ S)
  have hs : ∀ p ∈ s, p.Prime ∧ 9 < p := by
    intro p hp
    obtain ⟨h,h',_⟩ := mem_filter.mp hp
    exact ⟨Nat.prime_of_mem_primesLE h,hk.trans_lt h'⟩
  have hsub : s ⊆ S.primesLE := by
    intro p hp
    exact Nat.mem_primesLE.mpr ⟨(mem_filter.mp hp).2.2,(hs p hp).1⟩
  have hd : (∏ p ∈ s, p) ∣ primorial S :=
    Finset.prod_dvd_prod_of_subset s S.primesLE id hsub
  have hle : (∏ p ∈ s, p) ≤ Nat.lcmUpto S :=
    Nat.le_of_dvd (Nat.lcmUpto_pos _) (hd.trans (Nat.primorial_dvd_lcmUpto _))
  have hm := (hprod s hs).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hle 2))
  have hpos : ∀ p ∈ s, 0 < (p:ℝ)^(best m p k) :=
    fun p hp => pow_pos (by exact_mod_cast (hs p hp).1.pos) _
  have hc := log_le_log (Finset.prod_pos hpos)
    (show (∏ p ∈ s, (p:ℝ)^(best m p k)) ≤ (A:ℝ) * (Nat.lcmUpto S : ℝ)^2 by
      exact_mod_cast hm)
  have hl : 0 < (Nat.lcmUpto S : ℝ) := by exact_mod_cast Nat.lcmUpto_pos _
  rw [log_prod (fun p hp => (hpos p hp).ne'), log_mul (by positivity) (by positivity),
    log_pow] at hc
  simp only [log_pow, Nat.cast_ofNat] at hc
  unfold s at hc
  rw [sum_filter] at hc
  simpa only [hit, apply_ite Nat.cast, Nat.cast_zero, ite_mul, zero_mul] using hc

theorem mass_bound {m : Fin 4 → ℕ} {S k N A : ℕ}
    (hS : 0 < S) (hN : S ≤ N) (hk : 9 ≤ k) (ha : 0 < A)
    (hprod : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ 9 < p) →
      (∏ p ∈ s, p^(best m p k)) ≤ A * (∏ p ∈ s, p)^2) :
    mass N (fun q => (hit m S k q : ℝ)) ≤
      log (A:ℝ) + 2 * log (Nat.lcmUpto S : ℝ) +
        2 * (k:ℝ) * log (Nat.lcmUpto S.sqrt : ℝ) := by
  refine le_trans ?_ (add_le_add_left (first_bound (N:=N) (S:=S) hk ha hprod) _)
  rw [← mass_cut ((Nat.sqrt_le_self S).trans hN), mass, mass, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun p hp => ?_
  rw [← mul_assoc, ← add_mul]
  apply mul_le_mul_of_nonneg_right _ (log_nonneg (by exact_mod_cast
    (Nat.prime_of_mem_primesLE hp).one_le))
  exact_mod_cast powers_le (m:=m) (k:=k) (Nat.prime_of_mem_primesLE hp) hS hN

end Erdos699.Peaks.Eight.FourPoint.Floor
