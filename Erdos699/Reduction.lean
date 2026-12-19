module

public import Erdos699.CubicCenter
public import Erdos699.IndexBound
public import Erdos699.Small

/-!
# What remains of the original statement

We keep the unrestricted proposition in Target. The theorem below is a two-way
reduction. No proof of the residual cases is assumed in the environment.
-/

@[expose] public section
namespace Erdos699

/-- Necessary conditions in the cubic case, with the same prime threshold as the question. -/
theorem cubic_constraints {n j : ℕ} (hj : 3 < j) (hjn : j ≤ n / 2)
    (hbad : ¬ ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ p ∣ Nat.gcd (n.choose 3) (n.choose j)) :
    4 ∣ n ∧ 2 * j < n ∧ n ^ 4 < 192 * j ^ 5 ∧ n ^ 5 < 2500 * (n - 2 * j) ^ 6 := by
  have h : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2 := by
    intro p hp hd
    have := hp.two_le
    by_contra hne
    exact hbad ⟨p, hp, by omega, hd⟩
  have hn : 2 * j ≤ n := by omega
  obtain ⟨h₁, h₂, _⟩ := Erdos699I3.i3_constraints hj hn h
  exact ⟨h₁, h₂, Erdos699I3.i3_edge hj hn h, Erdos699I3.i3_center hj hn h⟩

/-- All sufficiently large rows can be restricted to i < 122. For each i
below that cutoff, n and j may still range over infinitely many integers. -/
theorem reduction :
    ∃ N : ℕ, Statement ↔
      ∀ n i j : ℕ, 3 ≤ i → i < j → j ≤ n / 2 → n ≤ j ^ 2 →
        (122 ≤ i → n ≤ N) →
        n.choose (i / 2) ≤ n ^ (2 * i.primeCounting) →
        (i = 3 → 4 ∣ n ∧ 2 * j < n ∧ n ^ 4 < 192 * j ^ 5 ∧
          n ^ 5 < 2500 * (n - 2 * j) ^ 6) →
        ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) := by
  obtain ⟨N, hN⟩ := eventual_rows_from_122
  refine ⟨N, ?_, ?_⟩
  · intro h n i j hi hij hj _ _ _ _
    exact h n i j (by omega) hij hj
  · intro h n i j hi hij hj
    by_cases hi2 : i ≤ 2
    · exact of_le_two hi hij hj hi2
    by_contra hbad
    refine hbad (h n i j (by omega) hij hj ?_ ?_ (split_bound hij hj (by omega) hbad) ?_)
    · exact le_of_not_gt (fun hs => hbad (of_sq_lt n i j hi hij hj hs))
    · intro hi'
      by_contra! hn
      obtain ⟨p, hp, hpi, hd⟩ := hN n i j hn hi' hij hj
      exact hbad ⟨p, hp, hpi.le, hd⟩
    · rintro rfl
      exact cubic_constraints hij hj hbad

end Erdos699
