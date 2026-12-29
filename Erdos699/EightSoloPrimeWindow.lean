module

public import Erdos699.EightSoloPrimeOverlap
public import Erdos699.SevenMassLCM

/-!
# One large common divisor across two long intervals of columns

Remove the gcd with lcm(1,...,K+7) just once, independently of the
number of columns. The remaining integer is coprime to the central
coefficient and divides both columns at every distance from 4 to K.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.SoloPrime

set_option Elab.async false
set_option maxHeartbeats 2500000
set_option exponentiation.threshold 1000000000

def survivor (n j K : ℕ) :=
  overlap n j 4 4 / Nat.gcd (overlap n j 4 4) (Nat.lcmUpto (7+K))

theorem survivor_dvd (n j K : ℕ) : survivor n j K ∣ overlap n j 4 4 :=
  Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)

theorem survive {n j K z : ℕ} (hd : overlap n j 4 4 ∣ Nat.lcmUpto (7+K) * z) :
    survivor n j K ∣ z := by
  have hg := Nat.gcd_pos_of_pos_right (overlap n j 4 4) (Nat.lcmUpto_pos (7+K))
  apply (Nat.coprime_div_gcd_div_gcd hg).dvd_of_dvd_mul_left
  apply (Nat.mul_dvd_mul_iff_left hg).mp
  rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _), ← mul_assoc,
    Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]
  exact hd

theorem prefix_interval {n x k K : ℕ} (hx : 8 < x) (hxn : x ≤ n)
    (hk : 4 ≤ k) (hK : k ≤ K) (hkx : k ≤ x) :
    prefixPart n x 4 ∣ Nat.lcmUpto (7+K) * G n (x-k) := by
  apply prefix_of_parts hx hxn le_rfl
  intro s hs
  apply part_to_shift hx hxn le_rfl hs hk hkx
  intro p hp _
  apply (hp.pow_dvd_iff_le_factorization (Nat.lcmUpto_ne_zero _)).mpr
  rw [Nat.factorization_lcmUpto _ hp]
  exact Nat.log_mono_right (by omega)

theorem survivor_columns {n j k K : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hk : 4 ≤ k) (hK : k ≤ K) (hkj : k ≤ j) :
    survivor n j K ∣ G n (j-k) ∧ survivor n j K ∣ G n (j+k) := by
  constructor
  · exact survive ((Nat.gcd_dvd_left _ _).trans (prefix_interval hij (by omega) hk hK hkj))
  have hs : G n (n-j-k) = G n (j+k) := by
    rw [G,G,Nat.sub_sub,Nat.choose_symm (by omega : j+k ≤ n)]
  rw [← hs]
  exact survive ((Nat.gcd_dvd_right _ _).trans
    (prefix_interval (by omega) (by omega) hk hK (by omega)))

theorem survivor_size {n j K : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ G n j)
    (hr : residues n 3 = ⟨5,1,0,2⟩) :
    n^2349233 < (2^(6+2*(7+K)) * survivor n j K)^1000000 := by
  have hg := Nat.gcd_dvd_right (overlap n j 4 4) (Nat.lcmUpto (7+K))
  have h := (Nat.le_of_dvd (Nat.lcmUpto_pos _) hg).trans (Erdos699.Seven.Analytic.lcm_upper _)
  apply (square_large hij hj hbad hr).trans_le
  apply Nat.pow_le_pow_left
  rw [pow_add,pow_mul]
  apply le_trans _ (Nat.mul_le_mul_right (survivor n j K)
    (Nat.mul_le_mul (by decide : 56 ≤ 2^6) h))
  rw [Nat.mul_assoc, survivor, Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]

private theorem scale {x m n h r : ℕ} (hx : 0 < x) (hn : x^h ≤ n)
    (he : m*1000000 ≤ h*r) : (x^m)^1000000 ≤ n^r := by
  apply le_trans _ (Nat.pow_le_pow_left hn r)
  rw [← pow_mul, ← pow_mul]
  exact Nat.pow_le_pow_right hx he

private theorem scale_one {x m n h : ℕ} (hx : 0 < x) (hn : x^h ≤ n)
    (he : m*1000000 ≤ h) : (x^m)^1000000 ≤ n := by
  rw [← pow_mul]
  exact (Nat.pow_le_pow_right hx he).trans hn

theorem survivor_square {n j K : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ G n j)
    (hr : residues n 3 = ⟨5,1,0,2⟩)
    (hK : 6+2*(7+K) ≤ 500*349233) :
    n^2 < survivor n j K := by
  have hn := CyclicEight.order5102_large hij hj hbad hr
  have hbound : (2^(6+2*(7+K)))^1000000 ≤ n^349233 := by
    exact scale (by decide) hn (by clear * - hK; omega)
  by_contra! h
  apply (survivor_size (K:=K) hij hj hbad hr).not_ge
  rw [mul_pow]
  apply (Nat.mul_le_mul hbound (Nat.pow_le_pow_left h 1000000)).trans_eq
  rw [← pow_mul,← pow_add]

/-- A single divisor greater than n² works simultaneously for the
174616474 indicated columns, but is coprime to the middle coefficient. -/
theorem long_window {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩) :
    ∃ d : ℕ, n^2 < d ∧ d ∣ n.choose 8 ∧ d.Coprime (n.choose j) ∧
      ∀ k : ℕ, 4 ≤ k → k ≤ 87308240 → d ∣ n.choose (j-k) ∧ d ∣ n.choose (j+k) := by
  have hd := survivor_dvd n j 87308240
  refine ⟨_,survivor_square hij hj hbad hr (by decide),hd.trans (overlap_dvd hij hj le_rfl),
    (overlap_coprime hij hj hbad le_rfl).of_dvd_left hd,?_⟩
  intro k hk hK
  have hkj : k ≤ j := by
    have hn := CyclicEight.order5102_large hij hj hbad hr
    have hbig := Ord5102.column_large hij hj hbad hr
    have hle : (2^27)^1000000 ≤ n := by
      exact scale_one (by decide) hn (by decide)
    have hj' := (Nat.pow_lt_pow_iff_left (by decide : 1000000 ≠ 0)).mp
      ((hle.trans (Nat.le_self_pow (by decide : 957000 ≠ 0) n)).trans_lt hbig)
    exact hK.trans ((by decide : 87308240 ≤ 2^27).trans hj'.le)
  have hp := survivor_columns hij hj hk hK hkj
  exact ⟨hp.1.trans (Nat.gcd_dvd_right _ _),hp.2.trans (Nat.gcd_dvd_right _ _)⟩

end Erdos699.Peaks.Eight.SoloPrime
