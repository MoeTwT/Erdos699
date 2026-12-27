module

public import Erdos699.SevenPrimeMass
public import Erdos699.SevenSharp39

/-!
# Keeping the factors from the large prime powers

Only one power of a sufficiently large prime can lie above the cutoff.
The smaller prime powers are charged to a least common multiple. The
bounded set of small primes has a polynomial contribution.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.AP.Interval
open Erdos699.Seven.Analytic Finset

set_option Elab.async false
set_option maxHeartbeats 1200000

def small (N B : ℕ) := ∏ q ∈ range (B+1), q ^ Nat.log q N

theorem small_le {N : ℕ} (hN : 0 < N) (B : ℕ) : small N B ≤ N^(B+1) := by
  have h := Finset.prod_le_prod (s:=range (B+1)) (f:=fun q => q^Nat.log q N) (g:=fun _ => N)
    (fun q _ => Nat.pow_log_le_self q hN.ne')
  simpa only [small,Finset.prod_const,Finset.card_range] using h

theorem small_pos (N B : ℕ) : 0 < small N B := by
  apply prod_pos
  intro p _
  by_cases hp : p = 0
  · simp [hp]
  exact pow_pos (Nat.pos_of_ne_zero hp) _

theorem small_dvd {p B : ℕ} (h : p ≤ B) (N : ℕ) : p^Nat.log p N ∣ small N B :=
  dvd_prod_of_mem _ (mem_range.mpr (Nat.lt_succ_of_le h))

private theorem cut {N u p : ℕ} {f : ℕ → ℕ} (hp : p.Prime) (hu : 0 < u) (hN : u ≤ N)
    (hf : ∀ i : ℕ, 0 < i → f (p^i) ≤ if p^i ≤ u then 1 else 0) :
    (pack N f).factorization p ≤ Nat.log p u := by
  rw [val_pack _ _ hp]
  split
  · have hh : (Ico 1 (N+2)).filter (fun i => p^i ≤ u) = Icc 1 (Nat.log p u) := by
      ext i
      rw [mem_filter,mem_Ico,mem_Icc,← Nat.le_log_iff_pow_le hp.one_lt hu.ne']
      have := Nat.log_le_self p u
      omega
    refine (sum_le_sum (s:=Ico 1 (N+2)) fun i h => hf i (mem_Ico.mp h).1).trans ?_
    rw [← sum_filter,hh,sum_const,smul_eq_mul,mul_one,Nat.card_Icc]
    omega
  · exact Nat.zero_le _

theorem mass_dvd {N B u y a z : ℕ} {f : ℕ → ℕ} (hN : 0 < N) (hu : 0 < u)
    (hU : u ≤ N) (hn : N ≤ u*B) (hy : 0 < y) (hz : 0 < z) (ha : a ∣ z)
    (hsmall : ∀ p : ℕ, p.Prime → B < p → ¬ p ∣ a)
    (hF : ∀ q : ℕ, f q ≤ if q ≤ N then 1 else 0)
    (hlarge : ∀ p e : ℕ, p.Prime → B < p → 0 < e → u < p^e → f (p^e) = 1 →
      ¬p^e ∣ y → p ∣ z) :
    pack N f * a ∣ small N B * Nat.lcmUpto u * y * z := by
  have hA : a ≠ 0 := Nat.ne_of_gt (Nat.pos_of_dvd_of_pos ha hz)
  have hs := (small_pos N B).ne'
  have hl := Nat.lcmUpto_ne_zero u
  have hK := (pack_pos N f).ne'
  apply (Nat.factorization_prime_le_iff_dvd (mul_ne_zero hK hA)
    (mul_ne_zero (mul_ne_zero (mul_ne_zero hs hl) hy.ne') hz.ne')).mp
  intro p hp
  rw [Nat.factorization_mul hK hA,
    Nat.factorization_mul (mul_ne_zero (mul_ne_zero hs hl) hy.ne') hz.ne',
    Nat.factorization_mul (mul_ne_zero hs hl) hy.ne',Nat.factorization_mul hs hl]
  simp only [add_apply,Nat.factorization_lcmUpto _ hp]
  have hx := cut (f:=f) hp hN le_rfl (fun i _ => hF (p^i))
  have hz' := (Nat.factorization_prime_le_iff_dvd hA hz.ne').mpr ha p hp
  rcases le_or_gt p B with h|h
  · have hd := (hp.pow_dvd_iff_le_factorization hs).mp (small_dvd h N)
    omega
  rw [Nat.factorization_eq_zero_of_not_dvd (hsmall p hp h)]
  have hlog : Nat.log p N ≤ Nat.log p u + 1 := by
    rw [← Nat.log_mul_base hp.one_lt hu.ne']
    exact Nat.log_mono_right (hn.trans (Nat.mul_le_mul_left _ h.le))
  by_cases hd : p ∣ y*z
  · have hyz := (hp.dvd_iff_one_le_factorization (mul_ne_zero hy.ne' hz.ne')).mp hd
    rw [Nat.factorization_mul hy.ne' hz.ne',add_apply] at hyz
    omega
  have hq : (pack N f).factorization p ≤ Nat.log p u := by
    apply cut hp hu hU
    intro e he
    have hf := hF (p^e)
    split
    · split at hf <;> omega
    next ht =>
      by_contra! hh
      have hi : f (p^e) = 1 := by split at hf <;> omega
      have hn' : ¬ p^e ∣ y :=
        fun h' => hd (dvd_mul_of_dvd_left ((dvd_pow_self p he.ne').trans h') _)
      exact hd (dvd_mul_of_dvd_right (hlarge p e hp h he (by omega) hi hn') _)
  omega

end Erdos699.Peaks.Eight.AP.Interval
