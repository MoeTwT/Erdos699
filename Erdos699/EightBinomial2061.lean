module

public import Erdos699.EightBinomialCuts
public import Erdos699.EightResidualGap

/-!
# Four unconditional restrictions in order 2061

The lower bound on the depth at 3 saturates its term in every row.
This leaves inequalities involving only the depths at 2 and 7.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.BinomialCuts
open Nine Nine.Combine

set_option maxHeartbeats 1500000

theorem necessary {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨2,0,6,1⟩) :
    let x := levels n
    min x.a 547459 + min x.d 845301 < 1373342 ∧
    min x.a 503663 + min x.d 873329 < 1354803 ∧
    min x.a 507779 + min x.d 900326 < 1373608 ∧
    min x.a 455203 + min x.d 912797 < 1352600 := by
  have hi := ((CommonPeaks.lower_cases hij hj hbad).1 hr).1
  have hb : 763120 ≤ (levels n).b := (Residual.ranges_of_order hij hj hbad (Or.inl hr)).1.2.1
  have h0 := valid0 hi
  have h1 := valid1 hi
  have h2 := valid2 hi
  have h3 := valid3 hi
  simp only [Row.holds, Row.value, cut0, cut1, cut2, cut3, one_mul, zero_mul, min_self] at h0 h1 h2 h3
  dsimp only
  exact ⟨by clear * - h0 hb; omega, by clear * - h1 hb; omega,
    by clear * - h2 hb; omega, by clear * - h3 hb; omega⟩

theorem high_seven {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨2,0,6,1⟩) (hd : 897397 ≤ (levels n).d) :
    (levels n).a ≤ 455202 := by
  have h := (necessary hij hj hbad hr).2.2.2
  omega

end Erdos699.Peaks.Eight.BinomialCuts
