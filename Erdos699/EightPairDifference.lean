module

public import Erdos699.EightKrawtchoukSize
import all Erdos699.EightKrawtchoukSize

/-!
# Finite differences of the exact quotients of paired factors

For consecutive t put R_t = 420 (j−a_t)(j−b_t)/(n−t). First differences
are bounded. A second difference produces an integer linear combination
of n and j whose size and coefficients are bounded independently of n.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.PairMass

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 1000000000

private theorem small_power {a x n e : ℕ} (ha : a ≤ x^100)
    (hn : x^100000000 ≤ n) (he : 0 < e) : a^1000000 ≤ n^e := by
  apply (Nat.pow_le_pow_left ha _).trans
  rw [← pow_mul]
  exact hn.trans (Nat.le_self_pow he.ne' _)

theorem no_linear {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    {A B : ℤ} (ha : A.natAbs ≤ 1000000) (hb : B.natAbs ≤ 1000000)
    (hd : (A*n+B*j).natAbs ≤ 1000000) : A = 0 ∧ B = 0 := by
  by_contra! h
  have hs : (A+B+A).natAbs ≤ 4000000 := by omega
  have hp : ((A+B)*A).natAbs ≤ 4000000^2 := by
    rw [Int.natAbs_mul, pow_two]
    exact Nat.mul_le_mul (by omega) (by omega)
  have he : (A+B)*j+A*((n-j:ℕ):ℤ) = A*n+B*j := by
    rw [Nat.cast_sub (by omega : j ≤ n)]
    ring
  have hne : A+B ≠ 0 ∨ A ≠ 0 := by omega
  have hn := large hij hj hbad
  exact strip_aux hij hj hbad hne hs hp
    (small_power (by decide +kernel) hn (by decide))
    (by rw [he]; exact small_power (hd.trans (by decide +kernel)) hn (by decide))

structure Sample (n j t S P R : ℤ) : Prop where
  sum_lo : 0 ≤ S
  sum_hi : S ≤ 10
  prod_lo : 0 ≤ P
  prod_hi : P ≤ 25
  pos : 0 < R
  eq : (n-t)*R = 420*(j*j - S*j + P)

private theorem quotient_bound {n j t S P R : ℤ} (hj : 8 < j) (hj' : 2*j ≤ n)
    (ht : t ≤ 7) (h : Sample n j t S P R) : R ≤ 420*n := by
  apply le_of_mul_le_mul_left _ (show 0 < n-t by omega)
  rw [h.eq]
  have hj0 : 0 ≤ j := by omega
  have hn0 : 0 ≤ n := by omega
  nlinarith [mul_nonneg h.sum_lo hj0, h.prod_hi,
    mul_le_mul_of_nonneg_right ht hn0, mul_nonneg hj0 (sub_nonneg.mpr hj'),
    mul_nonneg (sub_nonneg.mpr hj') hn0]

private theorem first_diff {n j t u S P R S' P' R' : ℤ}
    (hj : 8 < j) (hj' : 2*j ≤ n) (_ht : 0 ≤ t) (ht' : t ≤ 7) (hu : 0 ≤ u) (_hu' : u ≤ 7)
    (h : Sample n j t S P R) (h' : Sample n j u S' P' R') :
    R - R' ≤ 10000 := by
  have hb := quotient_bound hj hj' ht' h
  have he : n*(R-R') = t*R - u*R' + 420*((S'-S)*j+(P-P')) := by
    linear_combination h.eq - h'.eq
  apply le_of_mul_le_mul_left _ (show 0 < n by omega)
  rw [he]
  have hx := mul_le_mul_of_nonneg_right ht' h.pos.le
  have hy := mul_nonneg hu h'.pos.le
  have hz := mul_le_mul_of_nonneg_right (show S'-S ≤ 10 by linarith [h'.sum_hi,h.sum_lo])
    (show 0 ≤ j by omega)
  linarith [h.prod_hi,h'.prod_lo]

theorem second_diff {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    {t S P R S' P' R' S'' P'' R'' : ℤ} (ht : 4 ≤ t) (ht' : t ≤ 5)
    (h : Sample n j t S P R) (h' : Sample n j (t+1) S' P' R')
    (h'' : Sample n j (t+2) S'' P'' R'') :
    S-2*S'+S'' = 0 ∧ R-2*R'+R'' = 0 ∧
    2*(R'-R) + 420*(P-2*P'+P'') = 0 := by
  have hj0 : 8 < (j:ℤ) := by omega
  have hj1 : 2*(j:ℤ) ≤ n := by omega
  have hh := first_diff hj0 hj1 (by omega) (by omega) (by omega) (by omega) h h'
  have hi := first_diff hj0 hj1 (by omega) (by omega) (by omega) (by omega) h' h
  have hk := first_diff hj0 hj1 (by omega) (by omega) (by omega) (by omega) h' h''
  have hl := first_diff hj0 hj1 (by omega) (by omega) (by omega) (by omega) h'' h'
  have he : (R-2*R'+R'')*n + (420*(S-2*S'+S''))*j =
      t*(R-2*R'+R'') + 2*(R''-R') + 420*(P-2*P'+P'') := by
    linear_combination h.eq - 2*h'.eq + h''.eq
  have hS : (420*(S-2*S'+S'')).natAbs ≤ 1000000 := by
    have := h.sum_lo
    have := h.sum_hi
    have := h'.sum_lo
    have := h'.sum_hi
    have := h''.sum_lo
    have := h''.sum_hi
    omega
  have hR : (R-2*R'+R'').natAbs ≤ 1000000 := by omega
  have he' : ((R-2*R'+R'')*n + (420*(S-2*S'+S''))*j).natAbs ≤ 1000000 := by
    rw [he]
    have := h.prod_lo
    have := h.prod_hi
    have := h'.prod_lo
    have := h'.prod_hi
    have := h''.prod_lo
    have := h''.prod_hi
    interval_cases t <;> omega
  obtain ⟨hr,hs⟩ := no_linear hij hj hbad hR hS he'
  rw [hs,hr,mul_zero,zero_mul,zero_mul] at he
  omega

end Erdos699.Peaks.Eight.PairMass
