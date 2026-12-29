module

public import Erdos699.JetWeights

/-!
# Genus ceilings with twelve line restrictions

For each short interval of degrees we subtract a fixed nonnegative combination
of the line inequalities from a multiple of the target. The remaining point
weights are truncated at zero. Each is bounded by a multiple of the genus
cost plus the exact maximum of a concave quadratic on the natural numbers.
The resulting finite certificates do not assume the existence of a curve.
-/

@[expose] public section
namespace Erdos699.JetCover.Grid

set_option maxRecDepth 8000
set_option maxHeartbeats 1600000

/-- The maximum of `w*n - q*n*(n-1)` for natural `n` and positive `q`. -/
private def cost (w q : ℕ) : ℕ :=
  let t := w / (2 * q) + 1
  w * t - q * (t * (t - 1))

private theorem point_cost (w q n : ℕ) (hq : 0 < q) :
    w * n ≤ cost w q + q * (n * (n - 1)) := by
  let t := w / (2 * q) + 1
  have hdiv := Nat.div_add_mod w (2 * q)
  have hmod := Nat.mod_lt w (show 0 < 2 * q by omega)
  have ht : 2 * q * t = 2 * q * (w / (2 * q)) + 2 * q := Nat.mul_succ _ _
  have hl : 2 * q * t ≤ w + 2 * q := by omega
  have hu : w ≤ 2 * q * t := by omega
  have hsq (x : ℕ) : q * (x * (x - 1)) + q * x = q * x ^ 2 := by
    cases x with
    | zero => simp
    | succ j => rw [Nat.succ_sub_one]; ring
  change w * n ≤ w * t - q * (t * (t - 1)) + q * (n * (n - 1))
  suffices w * n + q * (t * (t - 1)) ≤ w * t + q * (n * (n - 1)) by omega
  clear ht hdiv hmod
  generalize t = j at *
  rcases lt_trichotomy n j with h | rfl | h
  · obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt h)
    have ha := Nat.mul_le_mul_right (v + 1) hl
    linarith only [ha, hsq n, hsq (n + 1 + v), Nat.zero_le (q * v * (v + 1))]
  · exact le_rfl
  · obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt h)
    have ha := Nat.mul_le_mul_right (v + 1) hu
    linarith only [ha, hsq j, hsq (j + 1 + v), Nat.zero_le (q * v * (v + 1))]

private theorem charge_lines (a : Fin 12 → ℕ) (d : ℕ) (m : Fin 36 → ℕ)
    (hline : ∀ l, (∑ i, hit l i * m i) ≤ d) :
    (∑ i, (∑ l, a l * hit l i) * m i) ≤ (∑ l, a l) * d := by
  simp_rw [Finset.sum_mul, Nat.mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun l _ => ?_
  rw [← Finset.mul_sum]
  exact Nat.mul_le_mul_left _ (hline l)

/-- The first finite check verifies the cost and line totals. The second
checks the resulting univariate inequality on the whole interval. -/
private theorem exclude (S : ℕ) (b : Fin 36 → ℕ) (lo hi p q C A : ℕ) (a : Fin 12 → ℕ)
    (hc : (∑ i, cost (p * b i - ∑ l, a l * hit l i) q) = C ∧ (∑ l, a l) = A ∧ 0 < q)
    (ht : ∀ t : Fin (hi + 1), lo ≤ t.val →
      C + q * ((t.val - 1) * (t.val - 2)) + A * t.val < p * (S * t.val + 1))
    (d : ℕ) (m : Fin 36 → ℕ) (hlo : lo ≤ d) (hhi : d ≤ hi)
    (h : (∑ i, m i * (m i - 1)) ≤ (d - 1) * (d - 2))
    (he : S * d < ∑ i, b i * m i) (hline : ∀ l, (∑ i, hit l i * m i) ≤ d) :
    False := by
  obtain ⟨hC, hA, hq⟩ := hc
  have hpoint (i) : p * (b i * m i) ≤ cost (p * b i - ∑ l, a l * hit l i) q +
      q * (m i * (m i - 1)) + (∑ l, a l * hit l i) * m i := by
    rw [← Nat.mul_assoc]
    refine le_trans ?_ (Nat.add_le_add_right (point_cost _ q (m i) hq) _)
    rw [← Nat.add_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hpoint i)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hC] at hs
  have ha := charge_lines a d m hline
  rw [hA] at ha
  have hsum := hs.trans (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left q h) C) ha)
  have hnum := ht ⟨d, Nat.lt_succ_of_le hhi⟩ hlo
  exact (Nat.not_le_of_lt (hsum.trans_lt hnum)) (Nat.mul_le_mul_left p he)

/-- An obstruction for 2015 or 1025 obeying all twelve line estimates has degree at most 85. -/
theorem ceilingA (d : ℕ) (m : Fin 36 → ℕ)
    (h : (∑ i, m i * (m i - 1)) ≤ (d - 1) * (d - 2))
    (he : 200 * d < ∑ i, weightsA i * m i)
    (hline : ∀ l, (∑ i, hit l i * m i) ≤ d) : d ≤ 85 := by
  have hd := genusA d m h he
  by_contra! hlo
  by_cases h90 : d ≤ 90
  · exact exclude 200 weightsA 86 90 21 20 154780 740 ![58,58,83,50,50,51,50,50,65,65,69,91]
      (by decide +kernel) (by decide +kernel) d m hlo h90 h he hline
  by_cases h100 : d ≤ 100
  · exact exclude 200 weightsA 91 100 8 7 63691 284 ![22,22,27,19,19,23,20,20,23,23,31,35]
      (by decide +kernel) (by decide +kernel) d m (by omega) h100 h he hline
  exact exclude 200 weightsA 101 106 5 4 42582 185 ![13,13,17,12,12,14,15,15,16,16,20,22]
    (by decide +kernel) (by decide +kernel) d m (by omega) hd h he hline

/-- For 5102 the corresponding ceiling is 66. -/
theorem ceilingB (d : ℕ) (m : Fin 36 → ℕ)
    (h : (∑ i, m i * (m i - 1)) ≤ (d - 1) * (d - 2))
    (he : 200 * d < ∑ i, weightsB i * m i)
    (hline : ∀ l, (∑ i, hit l i * m i) ≤ d) : d ≤ 66 := by
  have hd := genusB d m h he
  by_contra! hlo
  by_cases h71 : d ≤ 71
  · exact exclude 200 weightsB 67 71 8 9 42866 384 ![30,30,36,26,26,32,26,26,31,31,41,49]
      (by decide +kernel) (by decide +kernel) d m hlo h71 h he hline
  by_cases h81 : d ≤ 81
  · exact exclude 200 weightsB 72 81 2 2 11661 100 ![8,8,12,6,6,8,7,7,7,7,11,13]
      (by decide +kernel) (by decide +kernel) d m (by omega) h81 h he hline
  exact exclude 200 weightsB 82 87 1 1 6608 40 ![4,4,4,2,2,3,3,3,3,3,4,5]
    (by decide +kernel) (by decide +kernel) d m (by omega) hd h he hline

/-- A numerical example for 2015 and 1025 of excess four in degree 83. -/
theorem exampleA83 : ∃ m : Fin 36 → ℕ,
    (∑ i, m i * (m i - 1)) = (83 - 1) * (83 - 2) ∧
    (∑ i, weightsA i * m i) = 200 * 83 + 4 ∧ ∀ l, (∑ i, hit l i * m i) ≤ 83 := by
  refine ⟨![27, 12, 12, 7, 8, 7, 20, 21, 22, 20, 15, 18, 17, 18, 15,
    0, 6, 5, 5, 6, 0, 2, 11, 18, 19, 19, 11, 2, 0, 7, 14, 21, 21, 14, 6, 0], ?_⟩
  decide +kernel

/-- The ceiling for 5102 is attained in this numerical model. -/
theorem ceilingB_sharp : ∃ m : Fin 36 → ℕ,
    (∑ i, m i * (m i - 1)) = (66 - 1) * (66 - 2) ∧
    (∑ i, weightsB i * m i) = 200 * 66 + 1 ∧ ∀ l, (∑ i, hit l i * m i) = 66 := by
  refine ⟨![21, 11, 10, 5, 6, 5, 16, 17, 17, 16, 12, 14, 14, 14, 12,
    0, 5, 4, 4, 4, 0, 1, 9, 15, 15, 15, 9, 2, 0, 5, 11, 17, 17, 11, 5, 0], ?_⟩
  decide +kernel

end Erdos699.JetCover.Grid
