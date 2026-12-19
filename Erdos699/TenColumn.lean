module

public import Erdos699.TenEarly
public import Erdos699.TenMiddle
public import Erdos699.TenCompare
public import Erdos699.TenHigh

/-!
# Complete column ten

Short prime-residue certificates cover n < 8192. The next range uses
CRT and the factorial comparison, followed by the infinite range using
the Padé separation tree and the position-dependent ramp.
-/

@[expose] public section
namespace Erdos699

set_option exponentiation.threshold 3000000 in
/-- The original common-prime conjecture for all admissible rows in column ten. -/
theorem ten_column {n j : ℕ} (hij : 10 < j) (hj : j ≤ n / 2) :
    ∃ p : ℕ, p.Prime ∧ 10 ≤ p ∧ p ∣ Nat.gcd (n.choose 10) (n.choose j) := by
  rcases lt_or_ge n 8192 with hn | hn
  · exact TenEarly.early le_rfl le_rfl hij hj hn
  rcases lt_or_ge n (2^524288) with hu | hu
  · exact Peaks.Ten.compare_middle rfl hn
      (Peaks.TenCRT.middle (j := 10) (d := 3) (c := 1) (ps := [2,3,5,7])
        le_rfl (by decide +kernel) hn hu) hij hj
  exact Peaks.Ten.high hij hj hu

end Erdos699
