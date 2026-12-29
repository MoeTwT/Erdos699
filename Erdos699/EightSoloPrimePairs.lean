module

public import Erdos699.EightSoloPrimeOverlap

/-!
# Size of the gcds at two opposite shifts

Combining the retained central gcd and the two aligned products
charges a single interpolation loss. At the four equal distances
the exponents are 4658013, 6621014, 8544840, and 10349232.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.SoloPrime

set_option Elab.async false
set_option maxHeartbeats 2500000
set_option exponentiation.threshold 1000000000

private theorem cost_bound {k : ℕ} : cost k ≤ 11 := by
  unfold cost
  split <;> decide

theorem opposite_dvd {n j k l : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ G n j)
    (hk : 0 < k) (hk' : k ≤ 4) (hl : 0 < l) (hl' : l ≤ 4) :
    prefixPart n j k * prefixPart n (n-j) l * G n j ∣
      (360360 * (cost k * cost l)) * (G n (j-k) * G n (j+l)) := by
  have hc := Nat.coprime_mul_iff_left.mpr
    ⟨prefix_coprime hij (by omega) hk' hbad,
      prefix_coprime (by omega : 8 < n-j) (by omega) hl' hbad⟩
  apply hc.mul_dvd_of_dvd_of_dvd
  · have h₁ := prefix_to_column hij (by omega : j ≤ n) hk'
    have h₂ := prefix_to_column (by omega : 8 < n-j) (by omega : n-j ≤ n) hl'
    have hs : G n (n-j-l) = G n (j+l) := by
      rw [G,G,Nat.sub_sub,Nat.choose_symm (by omega : j+l ≤ n)]
    rw [hs] at h₂
    have h := Nat.mul_dvd_mul h₁ h₂
    rw [Nat.mul_mul_mul_comm] at h
    rw [Nat.mul_assoc]
    exact dvd_mul_of_dvd_right h _
  have hd := (opposite_lcm hij hj hk hk' hl hl').trans
    (Nat.mul_dvd_mul_left _ (lcm_dvd_product _ _))
  rw [Nat.mul_right_comm]
  exact dvd_mul_of_dvd_left hd _

private theorem absorb {n c P Q a b : ℕ} (hc : c^1000000 ≤ n)
    (h : n^a < P^1000000) (h' : P ≤ c * Q) (he : b+1 ≤ a) (hn : 0 < n) :
    n^b < Q^1000000 := by
  apply Nat.lt_of_mul_lt_mul_left (a:=n)
  rw [← pow_succ']
  apply (Nat.pow_le_pow_right hn he).trans_lt
  apply h.trans_le
  apply (Nat.pow_le_pow_left h' _).trans
  rw [mul_pow]
  exact Nat.mul_le_mul_right _ hc

private theorem small {n c x a b : ℕ} (hx : 0 < x) (hn : x^a ≤ n) (hc : c ≤ x^b) (he : b*1000000 ≤ a) :
    c^1000000 ≤ n := by
  apply (Nat.pow_le_pow_left hc _).trans
  rw [← pow_mul]
  exact (Nat.pow_le_pow_right hx he).trans hn

theorem opposite_large {n j k l : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩)
    (hk : 0 < k) (hk' : k ≤ 4) (hl : 0 < l) (hl' : l ≤ 4) :
    n^((k+l)*1000000 - error (max k l) + 2764899) <
      (G n (j-k) * G n (j+l))^1000000 := by
  have hP := prefix_large hij hj hbad hr (le_max_left k l) (le_max_right k l)
    (max_le hk' hl') (by omega)
  have hG : n^2764900 < (56 * G n j)^1000000 := by
    have H := Residual.gcd8_sharp hij hj hbad (Or.inr (Or.inl hr))
    rw [hr] at H
    exact H
  have h := Nat.mul_lt_mul_of_lt_of_lt hP hG
  rw [← pow_add,← mul_pow,Nat.mul_left_comm] at h
  have hpos (x : ℕ) : 0 < G n x := Nat.gcd_pos_of_pos_left _ (Nat.choose_pos (by omega))
  have hcost : 0 < cost k * cost l := by
    unfold cost
    split <;> split <;> decide
  have hle := Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos (by decide) hcost)
    (Nat.mul_pos (hpos _) (hpos _))) (opposite_dvd hij hj hbad hk hk' hl hl')
  have hc : 56 * (360360 * (cost k * cost l)) ≤ 2^40 :=
    (Nat.mul_le_mul_left 56 (Nat.mul_le_mul_left 360360
      (Nat.mul_le_mul cost_bound cost_bound))).trans (by decide)
  apply absorb (small (by decide) (CyclicEight.order5102_large hij hj hbad hr) hc (by decide)) h _ (by omega) (by omega)
  rw [Nat.mul_assoc 56]
  exact Nat.mul_le_mul_left _ hle

end Erdos699.Peaks.Eight.SoloPrime
