module

public import Erdos699.CountThird
public import Erdos699.Triangle
public import Erdos699.LargeIndex

/-!
# Finiteness from the weighted product

The height bound at a fixed smaller index is explicit. Uniform finiteness
also uses the large-index theorem, whose threshold comes from the weak PNT.
-/

@[expose] public section
namespace Erdos699

theorem row_bound_from_35 {n i j : ℕ} (hi : 35 ≤ i ∨ i = 29)
    (hij : i < j) (hj : j ≤ n / 2)
    (hbad : ¬ ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j)) :
    n ≤ i ^ ((3 * (2 * i / 3) + 1 - i) * i) := by
  refine triangle_row_bound (by omega) hij hj (by omega) (third_count i hi) ?_
  rintro ⟨p, hp, hpi, hd⟩
  exact hbad ⟨p, hp, by omega, hd⟩

theorem strict_row_bound_from_44 {n i j : ℕ} (hi : 44 ≤ i)
    (hij : i < j) (hj : j ≤ n / 2)
    (hbad : ¬ ∃ p : ℕ, p.Prime ∧ i < p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j)) :
    n ≤ i ^ ((3 * (2 * i / 3) + 1 - i) * i) :=
  triangle_row_bound (by omega) hij hj (by omega) (third_count_strict i hi) hbad

private theorem height_le {i I : ℕ} (hi : i < I) :
    i ^ ((3 * (2 * i / 3) + 1 - i) * i) ≤ (I + 1) ^ ((I + 1) * I) := by
  refine (Nat.pow_le_pow_left (show i ≤ I + 1 by omega) _).trans ?_
  exact Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul (by omega) hi.le)

/-- A single row threshold for all i ≥ 35, as well as i = 29. -/
theorem eventual_rows_from_35 :
    ∃ N : ℕ, ∀ n i j : ℕ, N < n → (35 ≤ i ∨ i = 29) → i < j → j ≤ n / 2 →
      ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) := by
  obtain ⟨I, hI⟩ := large_index
  refine ⟨(I + 1) ^ ((I + 1) * I), ?_⟩
  intro n i j hn hi hij hj
  rcases lt_or_ge i I with h | h
  · by_contra hbad
    exact hn.not_ge ((row_bound_from_35 hi hij hj hbad).trans (height_le h))
  · exact hI n i j h (by omega) hij hj

/-- An infinite range of the separate Erdős–Szekeres strengthening.
No assertion is made about the number of strict exceptions at smaller indices. -/
theorem strict_finite_from_44 :
    ∃ E : Finset (ℕ × ℕ × ℕ), ∀ n i j : ℕ, 44 ≤ i → i < j → j ≤ n / 2 →
      (n, i, j) ∉ E →
      ∃ p : ℕ, p.Prime ∧ i < p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) := by
  obtain ⟨I, hI⟩ := large_index_strict
  let N := (I + 1) ^ ((I + 1) * I)
  let S := Finset.range (N + 1)
  refine ⟨S ×ˢ S ×ˢ S, ?_⟩
  intro n i j hi hij hj hE
  rcases lt_or_ge i I with h | h
  · by_contra hbad
    have hn : n ≤ N := (strict_row_bound_from_44 hi hij hj hbad).trans (height_le h)
    apply hE
    simp only [S, Finset.mem_product, Finset.mem_range]
    omega
  · exact hI n i j h (by omega) hij hj

end Erdos699
