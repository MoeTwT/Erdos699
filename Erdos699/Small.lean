module

public import Erdos699.LeeBasic

@[expose] public section
namespace Erdos699

/-- Every two interior entries of a row have a common prime factor. -/
theorem common_prime {n i j : ℕ} (hi : 1 ≤ i) (hij : i < j) (hjn : j < n) :
    ∃ p : ℕ, p.Prime ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) := by
  have hlt : j.choose i < n.choose i := by
    obtain _ | k := i
    · omega
    calc
      j.choose (k + 1) < j.choose k + j.choose (k + 1) :=
        Nat.lt_add_of_pos_left (Nat.choose_pos (by omega))
      _ = (j + 1).choose (k + 1) := (Nat.choose_succ_succ' j k).symm
      _ ≤ n.choose (k + 1) := Nat.choose_le_choose _ hjn
  have hne : ¬ Nat.Coprime (n.choose i) (n.choose j) := by
    intro hc
    have hd := choose_dvd_gcd_mul (n := n) hij.le
    rw [hc.gcd_eq_one, one_mul] at hd
    exact hlt.not_ge (Nat.le_of_dvd (Nat.choose_pos hij.le) hd)
  obtain ⟨p, hp, h₁, h₂⟩ := Nat.Prime.not_coprime_iff_dvd.mp hne
  exact ⟨p, hp, Nat.dvd_gcd h₁ h₂⟩

theorem of_le_two {n i j : ℕ} (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ n / 2)
    (hi2 : i ≤ 2) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) := by
  obtain ⟨p, hp, hd⟩ := common_prime hi hij (show j < n by omega)
  exact ⟨p, hp, hi2.trans hp.two_le, hd⟩

end Erdos699
