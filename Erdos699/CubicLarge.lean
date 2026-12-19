module

public import Erdos699.CubicRows18
public import Erdos699.CubicRows26
public import Erdos699.CubicRows34
public import Erdos699.CubicRows37
public import Erdos699.CubicRows39
public import Erdos699.CubicRows40

/-!
# Two finite reductions for index three

The first excludes all rows of valuation below 40 without imposing a
size bound. The second also excludes rows through 10^15 of higher
valuation. Neither conclusion is an unrestricted proof of index three.
-/

@[expose] public section
namespace Erdos699I3
open Sieve

private theorem low {h : ℕ} (hl : 18 ≤ h) (hu : h < 40) : Clear h 0 := by
  interval_cases h
  · exact done18
  · exact done19
  · exact done20
  · exact done21
  · exact done22
  · exact done23
  · exact done24
  · exact done25
  · exact done26
  · exact done27
  · exact done28
  · exact done29
  · exact done30
  · exact done31
  · exact done32
  · exact done33
  · exact done34
  · exact done35
  · exact done36
  · exact done37
  · exact done38
  · exact done39

private theorem extra {h : ℕ} (hl : 40 ≤ h) (hu : h < 50) : Clear h (10^15) := by
  interval_cases h
  · exact done40
  · exact done41
  · exact done42
  · exact done43
  · exact done44
  · exact done45
  · exact done46
  · exact done47
  · exact done48
  · exact done49

/-- An unrestricted divisibility condition and a separate absolute lower
bound on any cubic counterexample. -/
theorem i3_large_row {n j : ℕ} (hj : 3 < j) (hjn : 2 * j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2) :
    2 ^ 40 ∣ n ∧ 10 ^ 15 < n := by
  obtain ⟨h, u, ho, hn⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : n ≠ 0)
  have hh : 18 ≤ h := by
    have hv := i3_two_power hj hjn hg
    rw [hn] at hv
    exact (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp
      (((Nat.coprime_two_left.mpr ho).pow_left 18).dvd_of_dvd_mul_right hv)
  have h40 : 40 ≤ h := by
    by_contra! ht
    exact low hh ht n j u hn ho (Or.inl rfl) hj hjn hg
  refine ⟨hn ▸ (Nat.pow_dvd_pow 2 h40).mul_right u, ?_⟩
  by_contra! hle
  have h50 : h < 50 := by
    by_contra! hge
    have hd : 2 ^ 50 ∣ n := hn ▸ (Nat.pow_dvd_pow 2 hge).mul_right u
    have := Nat.le_of_dvd (by omega : 0 < n) hd
    omega
  exact extra h40 h50 n j u hn ho (Or.inr hle) hj hjn hg

/-- The original conclusion at index three throughout both certified ranges. -/
theorem i3_certified {n j : ℕ} (hj : 3 < j) (hjn : j ≤ n / 2)
    (h : ¬ 2 ^ 40 ∣ n ∨ n ≤ 10 ^ 15) :
    ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ p ∣ Nat.gcd (n.choose 3) (n.choose j) := by
  by_contra hbad
  obtain ⟨hv, hl⟩ := i3_large_row hj (by omega : 2 * j ≤ n) (by
    intro p hp hd
    have := hp.two_le
    by_contra hn
    exact hbad ⟨p, hp, by omega, hd⟩)
  exact h.elim (· hv) hl.not_ge

end Erdos699I3
