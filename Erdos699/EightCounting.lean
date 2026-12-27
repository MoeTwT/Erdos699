module

public import Erdos699.EightGrowth
public import Erdos699.EightBlockCount

/-!
# A doubly logarithmic count with the current list of peak positions
-/

@[expose] public section
namespace Erdos699.Peaks.Eight

/-- Count rows below the stated height, allowing a different bad column in every row. -/
theorem count_exceptional_rows {s : Finset ℕ} (t : ℕ)
    (hbad : ∀ n ∈ s, n < 2^(100000000 * 2^t) ∧ ∃ j : ℕ, 8 < j ∧ j ≤ n/2 ∧
      ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j)) :
    s.card ≤ t * (2 * concentrated.length) := by
  refine count_of_power_gap (A:=2^100000000) (b:=2) t
    (fun n => residues n 3) (by decide) ?_ ?_ ?_
  · intro n hn
    obtain ⟨hu,j,hij,hj,h⟩ := hbad n hn
    rw [pow_mul] at hu
    exact ⟨large hij hj h,hu⟩
  · intro n hn
    obtain ⟨_,j,hij,hj,h⟩ := hbad n hn
    exact residues_mem hij hj h le_rfl (by decide)
  · intro n hn m hm hlt heq
    obtain ⟨_,j,hij,hj,h⟩ := hbad n hn
    obtain ⟨_,k,hik,hk,h'⟩ := hbad m hm
    exact (same_growth hij hj h hik hk h' hlt heq).trans
      (Nat.pow_le_pow_left (Nat.sub_le m n) 2)

end Erdos699.Peaks.Eight
