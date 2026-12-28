module

public import Erdos699.TriangleShift
public import Erdos699.EightResidualPeaks

/-!
# A sharper eighth-column bound for the degree-40 witness

The old eighth-column residual estimate used a factor `420` for every
unit of multiplicity, even at the selected peak. Here each off-peak
valuation is charged to the actual displacement from that prime's peak.
The resulting bound retains the same residual prime powers.
-/

@[expose] public section
namespace Erdos699.Peaks.Triangle
open Slots Finset Eight.Residual

set_option Elab.async false
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 4096

/-- Optimizing over rows retains at least the previous peak-row payment. -/
theorem shared_le_paid {n j p t : ℕ} (ht : t < 8) (m : ℕ → ℕ) :
    m t * shared n j t p ≤ paid n 8 j p m := by
  obtain ⟨u, hu, he⟩ := exists_mem_eq_sup (range (t + 1)) (by simp)
    (fun u ↦ (Nat.gcd (n - t) (j - u)).factorization p)
  unfold shared
  rw [he]
  apply le_trans _ (le_sup (f := fun s ↦ (range (s + 1)).sup fun v ↦
    m s * (Nat.gcd (n - s) (j - v)).factorization p) (mem_range.mpr ht))
  exact le_sup (f := fun v ↦ m t * (Nat.gcd (n - t) (j - v)).factorization p) hu

theorem cost_le_shared {n j p t : ℕ} (hp : p.Prime) (hn : 8 ≤ n)
    (ht : t < 8) (hd : top n 8 p ∣ n - t) (m : ℕ → ℕ) :
    cost n 8 j p m ≤ displacement 8 p t m + m t * (depth n 8 p - shared n j t p) := by
  rw [cost, rowProd_factorization hp hn ht hd, Nat.mul_sub]
  have h1 := offset_le 8 p t (depth n 8 p) m
  have h2 := shared_le_paid (n := n) (j := j) (p := p) ht m
  omega

/-- The displacement factor depends on four positions and the row weights. -/
def displaced (pos m : ℕ → ℕ) : ℕ :=
  ∏ p ∈ indices 9, p ^ displacement 8 p (pos p) m

theorem correction_dvd {n j : ℕ} (hn : 8 ≤ n) (pos m : ℕ → ℕ)
    (ht : ∀ p, pos p < 8) (hd : ∀ p, top n 8 p ∣ n - pos p) :
    correction n 8 j m ∣ displaced pos m *
      ∏ p ∈ indices 9, remainderPow n j (pos p) p ^ m (pos p) := by
  rw [correction, displaced, ← prod_mul_distrib]
  refine prod_dvd_prod_of_dvd _ _ fun p hp ↦ ?_
  rw [remainderPow, ← pow_mul, Nat.mul_comm _ (m (pos p)), ← pow_add]
  exact pow_dvd_pow p (cost_le_shared (mem_filter.mp hp).2 hn (ht p) (hd p) m)

/-- Any triangular witness in column eight admits the smaller displacement
factor in place of the common lcm raised to the total multiplicity. -/
theorem weighted_eight {n j F M D E C : ℕ} {m pos : ℕ → ℕ}
    (hij : 8 < j) (hj : j ≤ n / 2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (ht : ∀ p, pos p < 8) (hd : ∀ p, top n 8 p ∣ n - pos p)
    (hm : ∑ s ∈ range 8, m s = M) (he : E + D = M)
    (hF : 0 < F) (hb : F ≤ C * n ^ D) (hv : Eight.Covers j (n - j) F m) :
    n ^ E ≤ 2 ^ M * C * displaced pos m *
      ∏ p ∈ indices 9, remainderPow n j (pos p) p ^ m (pos p) := by
  have h := triangle_bound (by decide : 0 < 8) hij.le hj hbad hm he hF hb hv
  rw [Nat.mul_assoc (2 ^ M * C)]
  apply h.trans
  apply Nat.mul_le_mul_left
  apply Nat.le_of_dvd _ (correction_dvd (by omega) pos m ht hd)
  exact Nat.mul_pos (prod_pos fun _ hp ↦ pow_pos (mem_filter.mp hp).2.pos _)
    (prod_pos fun _ hp ↦ pow_pos (pow_pos (mem_filter.mp hp).2.pos _) _)

private theorem product_four (g : ℕ → ℕ) :
    (∏ p ∈ indices 9, g p) = g 2 * g 3 * g 5 * g 7 := by
  rw [show indices 9 = {2, 3, 5, 7} by decide +kernel]
  simp [mul_assoc]

/-- The new factor always divides the old factor, for any row weights. -/
theorem displaced_dvd {M : ℕ} (pos m : ℕ → ℕ) (ht : ∀ p, pos p < 8)
    (hm : ∑ s ∈ range 8, m s = M) : displaced pos m ∣ 420 ^ M := by
  have h420 : (∏ p ∈ indices 9, p ^ Nat.log p 7) = 420 := by decide +kernel
  rw [← h420, ← prod_pow, displaced]
  refine prod_dvd_prod_of_dvd _ _ fun p hp ↦ ?_
  rw [← pow_mul, Nat.mul_comm _ M]
  apply pow_dvd_pow
  rw [← hm, sum_mul]
  refine sum_le_sum fun s hs ↦ Nat.mul_le_mul_left _ ?_
  have hdist : Nat.dist s (pos p) ≤ 7 := by
    have := mem_range.mp hs
    have := ht p
    unfold Nat.dist
    omega
  by_cases he : s = pos p
  · simp [he, Nat.dist_self]
  apply Nat.le_log_of_pow_le (mem_filter.mp hp).2.one_lt
  exact (Nat.le_of_dvd (Nat.dist_pos_of_ne he) (Nat.ordProj_dvd _ _)).trans hdist

/-- The uniform bound covers all positions. Three selected placements allow
a smaller value using their actual four displacements. -/
def p40Budget (pos : ℕ → ℕ) : ℕ :=
  if pos 2 = 2 ∧ pos 3 = 0 ∧ pos 5 = 1 ∧ pos 7 = 5 then 1009 else
  if pos 2 = 5 ∧ pos 3 = 1 ∧ pos 5 = 0 ∧ pos 7 = 2 then 1044 else
  if pos 2 = 1 ∧ pos 3 = 0 ∧ pos 5 = 2 ∧ pos 7 = 5 then 1002 else 1150

private theorem p40_table : ∀ t : Fin 8,
    displacement 8 2 t Eight.P40.m ≤ 74 ∧ displacement 8 3 t Eight.P40.m ≤ 38 ∧
    displacement 8 5 t Eight.P40.m ≤ 29 ∧ displacement 8 7 t Eight.P40.m ≤ 9 := by
  decide +kernel

theorem p40_displaced (pos : ℕ → ℕ) (ht : ∀ p, pos p < 8) :
    2 ^ 90 * 2 ^ 833 * displaced pos Eight.P40.m ≤ 2 ^ p40Budget pos := by
  rw [displaced, product_four]
  unfold p40Budget
  split_ifs with h1 h2 h3
  · rw [h1.1, h1.2.1, h1.2.2.1, h1.2.2.2]
    decide +kernel
  · rw [h2.1, h2.2.1, h2.2.2.1, h2.2.2.2]
    decide +kernel
  · rw [h3.1, h3.2.1, h3.2.2.1, h3.2.2.2]
    decide +kernel
  · have h (p : ℕ) := p40_table ⟨pos p, ht p⟩
    refine le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2) (h 2).1)
        (Nat.pow_le_pow_right (by decide : 0 < 3) (h 3).2.1))
        (Nat.pow_le_pow_right (by decide : 0 < 5) (h 5).2.2.1))
        (Nat.pow_le_pow_right (by decide : 0 < 7) (h 7).2.2.2))) ?_
    decide +kernel

/-- The same degree-40 witness used to force the second position now gives
a uniform exponent at most 1150, previously 1708. -/
theorem p40_bound {n j : ℕ} (hij : 8 < j) (hj : j ≤ n / 2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    {pos : ℕ → ℕ} (ht : ∀ p, pos p < 8) (hd : ∀ p, top n 8 p ∣ n - pos p) :
    n ^ 28 ≤ 2 ^ p40Budget pos *
      ∏ p ∈ indices 9, remainderPow n j (pos p) p ^ Eight.P40.m (pos p) := by
  obtain ⟨F, hF, hb, hv⟩ := Eight.P40.witness hij hj
  have h := weighted_eight (M := 90) (E := 28) hij hj hbad ht hd
    (m := Eight.P40.m) (by decide +kernel) (by decide) hF hb hv
  exact h.trans (Nat.mul_le_mul_right _ (p40_displaced pos ht))

theorem p40Budget_le (pos : ℕ → ℕ) : p40Budget pos ≤ 1150 := by
  unfold p40Budget
  split_ifs <;> decide

/-- In the same millionth units as the previous residual comparison,
the additive loss drops from 17 to at most 11. -/
theorem p40_lower {n j : ℕ} (hij : 8 < j) (hj : j ≤ n / 2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    {pos : ℕ → ℕ} (ht : ∀ p, pos p < 8) (hd : ∀ p, top n 8 p ∣ n - pos p) :
    let w := (Nine.Quad.pack pos).map Eight.P40.m
    28000000 ≤ w.dot (vector n j pos) + w.sum + p40Budget pos / 100 :=
  weight_lower (pos := pos) (m := Eight.P40.m) (D := 28) (B := p40Budget pos)
    (Eight.large hij hj hbad) (by omega) (p40_bound hij hj hbad ht hd)

/-- Moving one modulus forward makes the residue of `j` automatically small
enough for the triangle condition on the shifted row. -/
theorem shifted_payment {n i j p t d : ℕ} (hp : p.Prime) (hn : i ≤ n)
    (hs : t + p ^ d < i) (hd : p ^ d ∣ n - t) (m : ℕ → ℕ) :
    m (t + p ^ d) * d ≤ paid n i j p m := by
  apply le_paid hp hn hs
  · rw [← Nat.sub_sub]
    exact Nat.dvd_sub hd dvd_rfl
  · exact (Nat.mod_lt _ (pow_pos hp.pos _)).le.trans (Nat.le_add_left _ _)

/-- At a 3-peak in row zero or one the peak may pay nothing. The row
three places later still pays nine powers of three. -/
theorem p40_three_gain {n j t : ℕ} (hn : 8 ≤ n) (hij : 8 < j) (ht : t ≤ 1)
    (hd : top n 8 3 ∣ n - t) (hj : t < j % 3) :
    9 + cost n 8 j 3 Eight.P40.m ≤ displacement 8 3 t Eight.P40.m +
      Eight.P40.m t * (depth n 8 3 - shared n j t 3) := by
  have hd3 : 3 ∣ n - t := by
    have hr : n % 3 < 8 := (Nat.mod_lt _ (by decide : 0 < 3)).trans (by decide)
    have hl : 1 ≤ depth n 8 3 := by
      apply le_trans _ (le_sup (f := fun s ↦ (n - s).factorization 3) (mem_range.mpr hr))
      apply (Nat.prime_three.pow_dvd_iff_le_factorization (by omega : n - n % 3 ≠ 0)).mp
      rw [pow_one]
      exact Nat.dvd_sub_mod n
    exact (dvd_pow_self 3 (Nat.ne_of_gt hl)).trans hd
  have hzero : shared n j t 3 = 0 := by
    refine Nat.eq_zero_of_le_zero (Finset.sup_le fun u hu ↦ ?_)
    have hut : u ≤ t := Nat.le_of_lt_succ (mem_range.mp hu)
    apply le_of_eq
    apply Nat.factorization_eq_zero_of_not_dvd
    intro e
    have huj := (Nat.modEq_iff_dvd' (by omega : u ≤ j)).mpr
      (e.trans (Nat.gcd_dvd_right _ _))
    have he : j % 3 = u := Eq.trans huj.symm (Nat.mod_eq_of_lt (by omega : u < 3))
    omega
  have hcase : t = 0 ∨ t = 1 := by omega
  have hpay : 9 ≤ paid n 8 j 3 Eight.P40.m := by
    apply le_trans _ (shifted_payment (j := j) (t := t) (d := 1) Nat.prime_three hn
      (by omega) (by simpa using hd3) Eight.P40.m)
    rcases hcase with rfl | rfl <;> decide +kernel
  have hconst : 9 ≤ displacement 8 3 t Eight.P40.m := by
    rcases hcase with rfl | rfl <;> decide +kernel
  have hle := offset_le 8 3 t (depth n 8 3) Eight.P40.m
  rw [cost, rowProd_factorization Nat.prime_three hn (by omega : t < 8) hd,
    hzero, Nat.sub_zero]
  omega

/-- In this residue class the improved correction still divides the old
peak-row product after being multiplied by the additional factor `3^9`. -/
theorem p40_correction_gain {n j : ℕ} (hn : 8 ≤ n) (hij : 8 < j)
    {pos : ℕ → ℕ} (ht : ∀ p, pos p < 8) (hd : ∀ p, top n 8 p ∣ n - pos p)
    (hres : pos 3 < j % 3) :
    3 ^ 9 * correction n 8 j Eight.P40.m ∣ displaced pos Eight.P40.m *
      ∏ p ∈ indices 9, remainderPow n j (pos p) p ^ Eight.P40.m (pos p) := by
  have he : (3 : ℕ) ^ 9 = ∏ p ∈ indices 9, p ^ (if p = 3 then 9 else 0) := by
    decide +kernel
  rw [he, correction, ← prod_mul_distrib, displaced, ← prod_mul_distrib]
  refine prod_dvd_prod_of_dvd _ _ fun p hp ↦ ?_
  rw [← pow_add, remainderPow, ← pow_mul, Nat.mul_comm _ (Eight.P40.m (pos p)), ← pow_add]
  apply pow_dvd_pow
  by_cases h : p = 3
  · subst p
    rw [ite_eq_left rfl]
    exact p40_three_gain hn hij (by omega) (hd 3) hres
  · rw [ite_eq_right h, zero_add]
    exact cost_le_shared (mem_filter.mp hp).2 hn (ht p) (hd p) Eight.P40.m

/-- A further fourteen binary exponent units are saved when `j` has
residue larger than the 3-peak position. For 2015, 5102 and 1025 the
resulting exponents are respectively 995, 1030 and 988. -/
theorem p40_shift_bound {n j : ℕ} (hij : 8 < j) (hj : j ≤ n / 2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    {pos : ℕ → ℕ} (ht : ∀ p, pos p < 8) (hd : ∀ p, top n 8 p ∣ n - pos p)
    (hres : pos 3 < j % 3) :
    n ^ 28 ≤ 2 ^ (p40Budget pos - 14) *
      ∏ p ∈ indices 9, remainderPow n j (pos p) p ^ Eight.P40.m (pos p) := by
  obtain ⟨F, hF, hb, hv⟩ := Eight.P40.witness hij hj
  have h := triangle_bound (i := 8) (m := Eight.P40.m) (M := 90) (E := 28)
    (by decide) hij.le hj hbad (by decide +kernel) (by decide) hF hb hv
  have hbudget : 14 ≤ p40Budget pos := by unfold p40Budget; split_ifs <;> decide
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < (2 : ℕ) ^ 14)
  rw [← Nat.mul_assoc, ← pow_add, Nat.add_sub_of_le hbudget]
  apply (Nat.mul_le_mul (by decide : (2 : ℕ) ^ 14 ≤ 3 ^ 9) h).trans
  rw [Nat.mul_left_comm]
  apply le_trans _ (Nat.mul_le_mul_right _ (p40_displaced pos ht))
  rw [Nat.mul_assoc (2 ^ 90 * 2 ^ 833)]
  apply Nat.mul_le_mul_left
  apply Nat.le_of_dvd _ (p40_correction_gain (by omega) hij ht hd hres)
  exact Nat.mul_pos (prod_pos fun _ hp ↦ pow_pos (mem_filter.mp hp).2.pos _)
    (prod_pos fun _ hp ↦ pow_pos (pow_pos (mem_filter.mp hp).2.pos _) _)

end Erdos699.Peaks.Triangle
