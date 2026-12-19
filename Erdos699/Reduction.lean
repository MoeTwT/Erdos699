module

public import Erdos699.CubicRational
public import Erdos699.CubicValuation
public import Erdos699.Growth
public import Erdos699.Finite
public import Erdos699.Small

/-!
# What remains of the original statement

We keep the unrestricted proposition in Target. The theorem below is a two-way
reduction. No proof of the residual cases is assumed in the environment.
-/

@[expose] public section
namespace Erdos699

/-- The three quantitative restrictions have no upper bound on the row. -/
def CubicRestrictions (n j : ℕ) : Prop :=
  2 ^ 18 ∣ n ∧ 2 * j < n ∧ n ^ 4 < 192 * j ^ 5 ∧ n ^ 5 < 2500 * (n - 2 * j) ^ 6 ∧
  (∀ u : ℕ, u ∣ n → Odd u → 127 * u ^ 4 < 27 * n) ∧
  (∀ q a : ℕ, 1 ≤ q → 2 * a ≤ q → 2 ^ 18 * q ^ 6 ≤ n →
    n ^ 2 < 8 * Nat.dist (q * j) (a * n) ^ 3)

/-- Necessary conditions in the cubic case, with the same prime threshold as the question. -/
theorem cubic_constraints {n j : ℕ} (hj : 3 < j) (hjn : j ≤ n / 2)
    (hbad : ¬ ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ p ∣ Nat.gcd (n.choose 3) (n.choose j)) :
    CubicRestrictions n j := by
  have h : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2 := by
    intro p hp hd
    have := hp.two_le
    by_contra hne
    exact hbad ⟨p, hp, by omega, hd⟩
  have hn : 2 * j ≤ n := by omega
  obtain ⟨-, h₂, _⟩ := Erdos699I3.i3_constraints hj hn h
  exact ⟨Erdos699I3.i3_two_power hj hn h, h₂, Erdos699I3.i3_edge hj hn h,
    Erdos699I3.i3_center hj hn h, fun _ => Erdos699I3.i3_odd_ratio hj hn h,
    fun _ _ => Erdos699I3.i3_rational_bound hj hn h⟩

/-- All sufficiently large rows can be restricted to i < 35, i ≠ 29. For each i
below that cutoff, n and j may still range over infinitely many integers. -/
theorem reduction :
    ∃ N : ℕ, Statement ↔
      ∀ n i j : ℕ, 3 ≤ i → i < j → j ≤ n / 2 → n ≤ j ^ 2 →
        ((35 ≤ i ∨ i = 29) → n ≤ N) →
        n.choose (i / 2) ≤ n ^ (2 * i.primeCounting) →
        (i = 3 → CubicRestrictions n j) →
        (4 ≤ i → i ≤ 5 → 2 ^ 30 ≤ n → 6 ∣ Nat.gcd (n.choose i) (n.choose j)) →
        ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) := by
  obtain ⟨N, hN⟩ := eventual_rows_from_35
  refine ⟨N, ?_, ?_⟩
  · intro h n i j hi hij hj _ _ _ _ _
    exact h n i j (by omega) hij hj
  · intro h n i j hi hij hj
    by_cases hi2 : i ≤ 2
    · exact of_le_two hi hij hj hi2
    by_contra hbad
    refine hbad (h n i j (by omega) hij hj ?_ ?_ (split_bound hij hj (by omega) hbad) ?_ ?_)
    · exact le_of_not_gt (fun hs => hbad (of_sq_lt n i j hi hij hj hs))
    · intro hi'
      by_contra! hn
      obtain ⟨p, hp, hpi, hd⟩ := hN n i j hn hi' hij hj
      exact hbad ⟨p, hp, hpi, hd⟩
    · rintro rfl
      exact cubic_constraints hij hj hbad
    · exact fun hi4 hi5 hn => six_dvd_of_small_bad hn hi4 hi5 hij hj hbad

end Erdos699
