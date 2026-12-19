module

public import Erdos699.CubicExt40
public import Erdos699.CubicExt46
public import Erdos699.CubicExt48
public import Erdos699.CubicExt50
public import Erdos699.CubicExt51
public import Erdos699.CubicExt52
public import Erdos699.CubicExt53
public import Erdos699.CubicExt54
public import Erdos699.CubicExt55

/-!
# Combining the certified ranges at index three

The valuation bound is valid without an upper bound on n. The separate
finite assertion includes all rows through 10^20.
-/

@[expose] public section
namespace Erdos699I3
open Sieve Sieve.Extended

private theorem all_levels {h : ℕ} (hl : 40 ≤ h) (hu : h < 54) : Clear h 0 := by
  interval_cases h
  · exact full40
  · exact full41
  · exact full42
  · exact full43
  · exact full44
  · exact full45
  · exact full46
  · exact full47
  · exact full48
  · exact full49
  · exact full50
  · exact full51
  · exact full52
  · exact full53

private theorem finite_levels {h : ℕ} (hl : 54 ≤ h) (hu : h < 67) :
    Clear h (10^20) := by
  interval_cases h
  · exact full54
  · exact full55
  · exact full56
  · exact full57
  · exact full58
  · exact full59
  · exact full60
  · exact full61
  · exact full62
  · exact full63
  · exact full64
  · exact full65
  · exact full66

theorem i3_frontier {n j : ℕ} (hj : 3 < j) (hjn : 2*j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2) :
    2^54 ∣ n ∧ 10^20 < n := by
  obtain ⟨h,u,ho,hn⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : n ≠ 0)
  have hh : 40 ≤ h := by
    have hv := (i3_large_row hj hjn hg).1
    rw [hn] at hv
    exact (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp
      (((Nat.coprime_two_left.mpr ho).pow_left 40).dvd_of_dvd_mul_right hv)
  have h54 : 54 ≤ h := by
    by_contra! ht
    exact all_levels hh ht n j u hn ho (Or.inl rfl) hj hjn hg
  refine ⟨hn ▸ (Nat.pow_dvd_pow 2 h54).mul_right u,?_⟩
  by_contra! hl
  have h67 : h < 67 := by
    by_contra! hge
    have hd : 2^67 ∣ n := hn ▸ (Nat.pow_dvd_pow 2 hge).mul_right u
    have := Nat.le_of_dvd (by omega : 0 < n) hd
    omega
  exact finite_levels h54 h67 n j u hn ho (Or.inr hl) hj hjn hg

/-- The original prime threshold at index 3 for every row outside
the residual range. -/
theorem i3_certified_frontier {n j : ℕ} (hj : 3 < j) (hjn : j ≤ n/2)
    (h : ¬ 2^54 ∣ n ∨ n ≤ 10^20) :
    ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ p ∣ Nat.gcd (n.choose 3) (n.choose j) := by
  by_contra hbad
  obtain ⟨hv,hl⟩ := i3_frontier hj (by omega : 2*j ≤ n) (by
    intro p hp hd
    have := hp.two_le
    by_contra hn
    exact hbad ⟨p,hp,by omega,hd⟩)
  exact h.elim (· hv) hl.not_ge

end Erdos699I3
