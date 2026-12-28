module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Tactic.Ring

/-!
# Extracting a degree bound from filtered dimensions

The degree cutoff can have a fixed shift and the rank can have a fixed
deficit. Once the scale exceeds these errors and the triangular multiplicity
costs, even one integral unit of excess weighted multiplicity contradicts
the dimension inequality. The passage to all degrees needs no real limits.
-/

@[expose] public section
namespace Erdos699.JetCover

/-- Dimension of bivariate polynomials of total degree strictly below `n`. -/
def tri (n : ℕ) : ℕ := n * (n + 1) / 2

theorem two_mul_tri (n : ℕ) : 2 * tri n = n * (n + 1) :=
  Nat.mul_div_cancel' (Nat.two_dvd_mul_add_one n)

theorem le_tri (n : ℕ) : n ≤ tri n := by
  by_cases hn : n = 0
  · exact hn ▸ Nat.zero_le _
  have h := Nat.mul_le_mul_left n (show 2 ≤ n + 1 by omega)
  rw [Nat.mul_comm n 2, ← two_mul_tri] at h
  omega

private theorem tri_shift {n m : ℕ} (hm : m ≤ n) :
    tri (n - m) + n * m + m = tri n + tri m := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [Nat.add_sub_cancel_left]
  have h : 2 * (tri a + (m + a) * m + m) = 2 * (tri (m + a) + tri m) := by
    simp only [Nat.mul_add, two_mul_tri]
    ring
  omega

/-- A single sufficiently large scale suffices for the integral degree bound. -/
theorem weighted_bound_shift_deficit_at {ι : Type} [Fintype ι] (D d c C : ℕ)
    (b m : ι → ℕ) (k : ℕ) (hk : (∑ i, tri (m i)) + c * d + C < k)
    (hd : d ≤ k * D + c) (hm : ∀ i, m i ≤ k * b i)
    (h : (∑ i, tri (k * b i)) + tri (k * D + c - d) ≤
      tri (k * D + c) + (∑ i, tri (k * b i - m i)) + C) :
    (∑ i, b i * m i) ≤ D * d := by
  have hs : (∑ i, (tri (k * b i - m i) + k * (b i * m i))) ≤
      ∑ i, (tri (k * b i) + tri (m i)) := by
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Nat.mul_assoc, ← tri_shift (hm i)]
    exact Nat.le_add_right _ _
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hs
  have hd' := tri_shift hd
  rw [Nat.add_mul, Nat.mul_assoc] at hd'
  have htd := le_tri d
  by_contra! hlt
  have habs := Nat.mul_le_mul_left k (Nat.succ_le_of_lt hlt)
  rw [Nat.mul_succ] at habs
  omega

/-- Unshifted, full-rank version of the single-scale bound. -/
theorem weighted_bound_at {ι : Type} [Fintype ι] (D d : ℕ) (b m : ι → ℕ) (k : ℕ)
    (hk : (∑ i, tri (m i)) < k) (hd : d ≤ k * D) (hm : ∀ i, m i ≤ k * b i)
    (h : (∑ i, tri (k * b i)) + tri (k * D - d) ≤
      tri (k * D) + ∑ i, tri (k * b i - m i)) :
    (∑ i, b i * m i) ≤ D * d :=
  weighted_bound_shift_deficit_at D d 0 0 b m k (by simpa using hk) hd hm h

/-- A fixed extra degree `c` and a uniform rank deficit `C` do not affect the bound. -/
theorem weighted_bound_shift_deficit {ι : Type} [Fintype ι] (D d c C : ℕ)
    (b m : ι → ℕ) (hD : 0 < D) (hb : ∀ i, 0 < b i)
    (h : ∀ k : ℕ, 0 < k → d ≤ k * D + c → (∀ i, m i ≤ k * b i) →
      (∑ i, tri (k * b i)) + tri (k * D + c - d) ≤
        tri (k * D + c) + (∑ i, tri (k * b i - m i)) + C) :
    (∑ i, b i * m i) ≤ D * d := by
  let k := d + (∑ i, tri (m i)) + c * d + C + 1
  have hk : (∑ i, tri (m i)) + c * d + C < k := by unfold k; omega
  have hd : d ≤ k * D + c := by
    have hkD := Nat.le_mul_of_pos_right k hD
    unfold k at *
    omega
  have hm : ∀ i, m i ≤ k * b i := by
    intro i
    have hi : tri (m i) ≤ ∑ j, tri (m j) :=
      Finset.single_le_sum (f := fun j => tri (m j)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have hkb := Nat.le_mul_of_pos_right k (hb i)
    exact (le_tri _).trans (hi.trans (by omega))
  exact weighted_bound_shift_deficit_at D d c C b m k hk hd hm (h k (by omega) hd hm)

/-- Shifted degree cutoff with full rank. -/
theorem weighted_bound_shift {ι : Type} [Fintype ι] (D d c : ℕ)
    (b m : ι → ℕ) (hD : 0 < D) (hb : ∀ i, 0 < b i)
    (h : ∀ k : ℕ, 0 < k → d ≤ k * D + c → (∀ i, m i ≤ k * b i) →
      (∑ i, tri (k * b i)) + tri (k * D + c - d) ≤
        tri (k * D + c) + ∑ i, tri (k * b i - m i)) :
    (∑ i, b i * m i) ≤ D * d :=
  weighted_bound_shift_deficit D d c 0 b m hD hb h

/-- The filtered dimension inequalities imply the weighted degree bound. -/
theorem weighted_bound {ι : Type} [Fintype ι] (D d : ℕ) (b m : ι → ℕ)
    (hD : 0 < D) (hb : ∀ i, 0 < b i)
    (h : ∀ k : ℕ, 0 < k → d ≤ k * D → (∀ i, m i ≤ k * b i) →
      (∑ i, tri (k * b i)) + tri (k * D - d) ≤
        tri (k * D) + ∑ i, tri (k * b i - m i)) :
    (∑ i, b i * m i) ≤ D * d :=
  weighted_bound_shift D d 0 b m hD hb h

/-- Group point weights by row, allowing both weight and multiplicity slack. -/
theorem row_bound {ι ρ : Type} [Fintype ι] [Fintype ρ] [DecidableEq ρ]
    {D d : ℕ} (row : ι → ρ) (b m : ι → ℕ) (q r : ρ → ℕ)
    (hq : ∀ t, q t ≤ ∑ i with row i = t, b i)
    (hr : ∀ i, r (row i) ≤ m i) (h : (∑ i, b i * m i) ≤ D * d) :
    (∑ t, q t * r t) ≤ D * d := by
  refine le_trans ?_ h
  rw [← Finset.sum_fiberwise Finset.univ row (fun i => b i * m i)]
  refine Finset.sum_le_sum fun t _ => (Nat.mul_le_mul_right (r t) (hq t)).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => Nat.mul_le_mul_left _ ?_
  rw [← (Finset.mem_filter.mp hi).2]
  exact hr i

end Erdos699.JetCover
