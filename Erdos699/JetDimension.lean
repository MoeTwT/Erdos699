module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Ring.Nat
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Numerical limits of the dimension and genus tests on the 36-point grid

The original two integral weight vectors are scaled by 200.
The general genus inequality works at any integral scale and on any
finite grid. Its two additional applications use scale 1000. The dimension hypothesis
allows the larger budget `d (d + 4)`, so the same estimate applies to both
the ordinary and symmetric dimension tests. For the genus budget, a discrete
quadratic estimate sharpens Cauchy by one degree in each case.

The examples at the two upper endpoints are multiplicity vectors only.
No existence of curves with those multiplicities is asserted.
-/

@[expose] public section
namespace Erdos699.JetCover

set_option maxRecDepth 4096

/-- Weights for placements 2015 and 1025, listed by rows of the triangular grid. -/
def weightsA : Fin 36 → ℕ := ![
  58,
  28, 28,
  18, 20, 18,
  49, 51, 51, 49,
  36, 43, 42, 43, 36,
  0, 13, 15, 15, 13, 0,
  9, 27, 41, 46, 41, 27, 9,
  2, 18, 33, 47, 47, 33, 18, 2]

/-- Weights for placement 5102, in the same order. -/
def weightsB : Fin 36 → ℕ := ![
  56,
  29, 29,
  18, 20, 18,
  49, 51, 51, 49,
  36, 43, 42, 43, 36,
  0, 12, 16, 16, 12, 0,
  10, 27, 41, 44, 41, 27, 10,
  2, 18, 32, 48, 48, 32, 18, 2]

theorem weightsA_stats :
    (∑ i, weightsA i) = 1026 ∧ (∑ i, weightsA i ^ 2) = 39176 ∧ ∀ i, weightsA i ≤ 58 := by
  decide +kernel

theorem weightsB_stats :
    (∑ i, weightsB i) = 1026 ∧ (∑ i, weightsB i ^ 2) = 38992 ∧ ∀ i, weightsB i ≤ 56 := by
  decide +kernel

private theorem dimension_core (b : Fin 36 → ℕ) (hs : (∑ i, b i) = 1026)
    (hq : (∑ i, b i ^ 2) ≤ 39176) (hb : ∀ i, b i ≤ 58) (d : ℕ) (r : Fin 36 → ℕ)
    (h : (∑ i, r i * (r i + 1)) ≤ d * (d + 4)) :
    (∑ i, b i * r i) ≤ 200 * d := by
  by_cases hd : d < 2
  · have hsmall : (∑ i, b i * r i) ≤ 29 * (d * (d + 4)) := by
      refine le_trans ?_ (Nat.mul_le_mul_left 29 h)
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => (Nat.mul_le_mul_right _ (hb i)).trans ?_
      cases hr : r i with
      | zero => simp
      | succ n =>
        have hle := Nat.mul_le_mul_left (n + 1) (show 2 ≤ n + 1 + 1 by omega)
        omega
    rcases show d = 0 ∨ d = 1 by omega with rfl | rfl <;> omega
  have ht : (∑ i, b i * (2 * r i + 1)) = 2 * (∑ i, b i * r i) + 1026 := by
    have he (i) : b i * (2 * r i + 1) = 2 * (b i * r i) + b i := by ring
    simp_rw [he, Finset.sum_add_distrib, ← Finset.mul_sum, hs]
  have hu : (∑ i, (2 * r i + 1) ^ 2) ≤ 4 * (d * (d + 4)) + 36 := by
    have he (i) : (2 * r i + 1) ^ 2 = 4 * (r i * (r i + 1)) + 1 := by ring
    simp_rw [he, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [← Finset.card_eq_sum_ones, Finset.card_univ, Fintype.card_fin]
    omega
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ b (fun i => 2 * r i + 1)
  rw [ht] at hcs
  by_contra! hbad
  have hl := Nat.pow_le_pow_left
    (show 400 * d + 1028 ≤ 2 * (∑ i, b i * r i) + 1026 by omega) 2
  have hbound := hl.trans (hcs.trans (Nat.mul_le_mul hq hu))
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ d by omega)
  have hp : 39176 * (4 * ((2 + u) * (2 + u + 4)) + 36) +
      (3296 * u ^ 2 + 208768 * u + 50800) = (400 * (2 + u) + 1028) ^ 2 := by ring
  omega

/-- The ordinary or symmetric dimension budget cannot violate the joint 2015 and 1025 bound. -/
theorem dimensionA (d : ℕ) (r : Fin 36 → ℕ)
    (h : (∑ i, r i * (r i + 1)) ≤ d * (d + 4)) :
    (∑ i, weightsA i * r i) ≤ 200 * d :=
  dimension_core weightsA weightsA_stats.1 weightsA_stats.2.1.le weightsA_stats.2.2 d r h

/-- The corresponding bound for 5102. -/
theorem dimensionB (d : ℕ) (r : Fin 36 → ℕ)
    (h : (∑ i, r i * (r i + 1)) ≤ d * (d + 4)) :
    (∑ i, weightsB i * r i) ≤ 200 * d :=
  dimension_core weightsB weightsB_stats.1 (weightsB_stats.2.1.le.trans (by decide))
    (fun i => (weightsB_stats.2.2 i).trans (by decide)) d r h

/-- The truncated value of `2*m - 1` at zero only decreases its square. -/
private theorem genus_square (m : ℕ) : (2 * m - 1) ^ 2 ≤ 4 * (m * (m - 1)) + 1 := by
  cases m with
  | zero => decide
  | succ n =>
    rw [show 2 * n.succ - 1 = 2 * n + 1 by omega, Nat.succ_sub_one]
    exact le_of_eq (by ring)

/-- Necessary Cauchy inequality for an integral excess over the weighted bound. -/
theorem genus_cut {N : ℕ} (b : Fin N → ℕ) (S W Q : ℕ)
    (hs : (∑ i, b i) = W) (hq : (∑ i, b i ^ 2) = Q)
    (d : ℕ) (m : Fin N → ℕ) (h : (∑ i, m i * (m i - 1)) ≤ (d - 1) * (d - 2))
    (he : S * d < ∑ i, b i * m i) :
    (2 * (S * d) + 2 - W) ^ 2 ≤ Q * (4 * ((d - 1) * (d - 2)) + N) := by
  have ht : 2 * (∑ i, b i * m i) ≤ (∑ i, b i * (2 * m i - 1)) + W := by
    rw [Finset.mul_sum, ← hs, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Nat.mul_left_comm, ← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ (by omega)
  have hu : (∑ i, (2 * m i - 1) ^ 2) ≤ 4 * ((d - 1) * (d - 2)) + N := by
    calc
      _ ≤ ∑ i, (4 * (m i * (m i - 1)) + 1) := Finset.sum_le_sum fun i _ => genus_square (m i)
      _ ≤ _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.card_eq_sum_ones,
          Finset.card_univ, Fintype.card_fin]
        omega
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ b (fun i => 2 * m i - 1)
  rw [hq] at hcs
  exact (Nat.pow_le_pow_left (by omega) 2).trans (hcs.trans (Nat.mul_le_mul_left _ hu))

private theorem genus_core (b : Fin 36 → ℕ) (Q : ℕ)
    (hs : (∑ i, b i) = 1026) (hq : (∑ i, b i ^ 2) = Q)
    (d : ℕ) (m : Fin 36 → ℕ) (h : (∑ i, m i * (m i - 1)) ≤ (d - 1) * (d - 2))
    (he : 200 * d < ∑ i, b i * m i) :
    (400 * d - 1024) ^ 2 ≤ Q * (4 * ((d - 1) * (d - 2)) + 36) := by
  have hv := genus_cut b 200 1026 Q hs hq d m h he
  rwa [show 2 * (200 * d) + 2 - 1026 = 400 * d - 1024 by omega] at hv

/-- Degree restriction for the left side of the (3,5) cut, at scale 1000. -/
theorem genus_left (b : Fin 36 → ℕ) (hs : (∑ i, b i) = 5134)
    (hq : (∑ i, b i ^ 2) = 991740) (d : ℕ) (m : Fin 36 → ℕ)
    (h : (∑ i, m i * (m i - 1)) ≤ (d - 1) * (d - 2))
    (he : 1000 * d < ∑ i, b i * m i) : d ≤ 263 := by
  by_contra! hd
  have hc := genus_cut b 1000 5134 991740 hs hq d m h he
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le (show 264 ≤ d by omega)
  rw [show 2 * (1000 * (264 + u)) + 2 - 5134 = 522868 + 2000 * u by omega,
    show 264 + u - 1 = 263 + u by omega, show 264 + u - 2 = 262 + u by omega] at hc
  have hp : 991740 * (4 * ((263 + u) * (262 + u)) + 36) +
      (33040 * u ^ 2 + 8818000 * u + 7897024) = (522868 + 2000 * u) ^ 2 := by ring
  omega

/-- Degree restriction for the right side of the (3,5) cut, at scale 1000. -/
theorem genus_right (b : Fin 36 → ℕ) (hs : (∑ i, b i) = 5140)
    (hq : (∑ i, b i ^ 2) = 992254) (d : ℕ) (m : Fin 36 → ℕ)
    (h : (∑ i, m i * (m i - 1)) ≤ (d - 1) * (d - 2))
    (he : 1000 * d < ∑ i, b i * m i) : d ≤ 280 := by
  by_contra! hd
  have hc := genus_cut b 1000 5140 992254 hs hq d m h he
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le (show 281 ≤ d by omega)
  rw [show 2 * (1000 * (281 + u)) + 2 - 5140 = 556862 + 2000 * u by omega,
    show 281 + u - 1 = 280 + u by omega, show 281 + u - 2 = 279 + u by omega] at hc
  have hp : 992254 * (4 * ((280 + u) * (279 + u)) + 36) +
      (30984 * u ^ 2 + 8768056 * u + 35980) = (556862 + 2000 * u) ^ 2 := by ring
  omega

/-- The maximum of `w*m - q*m*(m-1)` on natural numbers occurs at an integer
where the two adjacent first differences have opposite signs. -/
private theorem quadratic_max (w q m t : ℕ) (hl : 2 * q * t ≤ w + 2 * q)
    (hu : w ≤ 2 * q * t) :
    w * m + q * (t * (t - 1)) ≤ w * t + q * (m * (m - 1)) := by
  have hsq (x : ℕ) : q * (x * (x - 1)) + q * x = q * x ^ 2 := by
    cases x with
    | zero => simp
    | succ n => rw [Nat.succ_sub_one]; ring
  rcases lt_trichotomy m t with h | rfl | h
  · obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt h)
    have ha := Nat.mul_le_mul_right (u + 1) hl
    linarith only [ha, hsq m, hsq (m + 1 + u), Nat.zero_le (q * u * (u + 1))]
  · exact le_rfl
  · obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt h)
    have ha := Nat.mul_le_mul_right (u + 1) hu
    linarith only [ha, hsq t, hsq (t + 1 + u), Nat.zero_le (q * u * (u + 1))]

private def quadratic_cost (w q : ℕ) : ℕ :=
  let t := w / (2 * q) + 1
  w * t - q * (t * (t - 1))

private theorem quadratic_bound (w q m : ℕ) (hq : 0 < q) :
    w * m ≤ quadratic_cost w q + q * (m * (m - 1)) := by
  let t := w / (2 * q) + 1
  have hdiv := Nat.div_add_mod w (2 * q)
  have hmod := Nat.mod_lt w (show 0 < 2 * q by omega)
  have ht : 2 * q * t = 2 * q * (w / (2 * q)) + 2 * q := Nat.mul_succ _ _
  have hmax := quadratic_max w q m t (by omega) (by omega)
  change w * m ≤ w * t - q * (t * (t - 1)) + q * (m * (m - 1))
  omega

/-- An integral slope certificate for an individual degree. -/
private theorem genus_at (b : Fin 36 → ℕ) (d p q : ℕ) (hq : 0 < q)
    (hc : (∑ i, quadratic_cost (p * b i) q) + q * ((d - 1) * (d - 2)) < p * (200 * d + 1))
    (m : Fin 36 → ℕ) (h : (∑ i, m i * (m i - 1)) ≤ (d - 1) * (d - 2)) :
    (∑ i, b i * m i) ≤ 200 * d := by
  have hbound : p * (∑ i, b i * m i) ≤
      (∑ i, quadratic_cost (p * b i) q) + q * ((d - 1) * (d - 2)) := by
    refine le_trans ?_ (Nat.add_le_add_left (Nat.mul_le_mul_left q h) _)
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Nat.mul_assoc]
    exact quadratic_bound _ q _ hq
  by_contra! hbad
  exact (Nat.not_le_of_lt (hbound.trans_lt hc)) (Nat.mul_le_mul_left p hbad)

/-- For 2015 and 1025, Cauchy excludes degrees at least 108.
The discrete slope 16/15 excludes degree 107 as well. -/
theorem genusA (d : ℕ) (m : Fin 36 → ℕ)
    (h : (∑ i, m i * (m i - 1)) ≤ (d - 1) * (d - 2))
    (he : 200 * d < ∑ i, weightsA i * m i) : d ≤ 106 := by
  by_contra! hd
  by_cases h107 : d = 107
  · subst d
    exact (Nat.not_le_of_lt he) (genus_at weightsA 107 16 15 (by decide) (by decide +kernel) m h)
  have hc := genus_core weightsA 39176 weightsA_stats.1 weightsA_stats.2.1 d m h he
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le (show 108 ≤ d by omega)
  rw [show 400 * (108 + u) - 1024 = 42176 + 400 * u by omega,
    show 108 + u - 1 = 107 + u by omega, show 108 + u - 2 = 106 + u by omega] at hc
  have hp : 39176 * (4 * ((107 + u) * (106 + u)) + 36) +
      (3296 * u ^ 2 + 362848 * u + 67872) = (42176 + 400 * u) ^ 2 := by ring
  omega

/-- For 5102, Cauchy excludes degrees at least 89.
The discrete slope 36/41 excludes degree 88 as well. -/
theorem genusB (d : ℕ) (m : Fin 36 → ℕ)
    (h : (∑ i, m i * (m i - 1)) ≤ (d - 1) * (d - 2))
    (he : 200 * d < ∑ i, weightsB i * m i) : d ≤ 87 := by
  by_contra! hd
  by_cases h88 : d = 88
  · subst d
    exact (Nat.not_le_of_lt he) (genus_at weightsB 88 36 41 (by decide) (by decide +kernel) m h)
  have hc := genus_core weightsB 38992 weightsB_stats.1 weightsB_stats.2.1 d m h he
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le (show 89 ≤ d by omega)
  rw [show 400 * (89 + u) - 1024 = 34576 + 400 * u by omega,
    show 89 + u - 1 = 88 + u by omega, show 89 + u - 2 = 87 + u by omega] at hc
  have hp : 38992 * (4 * ((88 + u) * (87 + u)) + 36) +
      (4032 * u ^ 2 + 366400 * u + 5056) = (34576 + 400 * u) ^ 2 := by ring
  omega

/-- A numerical witness of excess one at degree 106. -/
theorem genusA_sharp : ∃ m : Fin 36 → ℕ,
    (∑ i, m i * (m i - 1)) = (106 - 1) * (106 - 2) ∧
    (∑ i, weightsA i * m i) = 200 * 106 + 1 := by
  refine ⟨![31, 15, 15, 10, 11, 10, 26, 28, 28, 26, 20, 23, 23, 23, 20,
    0, 7, 9, 8, 7, 0, 5, 15, 22, 25, 22, 15, 5, 2, 10, 18, 25, 25, 18, 10, 1], ?_⟩
  decide +kernel

/-- A numerical witness of excess two at degree 87. -/
theorem genusB_sharp : ∃ m : Fin 36 → ℕ,
    (∑ i, m i * (m i - 1)) = (87 - 1) * (87 - 2) ∧
    (∑ i, weightsB i * m i) = 200 * 87 + 2 := by
  refine ⟨![25, 13, 13, 9, 9, 8, 22, 23, 23, 22, 16, 19, 19, 19, 16,
    0, 6, 7, 7, 6, 0, 5, 12, 18, 20, 18, 12, 5, 1, 8, 14, 21, 21, 14, 8, 1], ?_⟩
  decide +kernel

end Erdos699.JetCover
