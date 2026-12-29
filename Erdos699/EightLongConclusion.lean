module

public import Erdos699.EightLongExclusion
public import Erdos699.EightBalanceConclusion
public import Erdos699.EightThirteenCaps

/-!
# Exclusion of small polynomial equations for 5102

The section checks for degrees seven and eight have been discharged here.
The only arithmetic assumptions are the original failed prime conclusion,
the placement of the four small primes, and the bounds on the indices.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint
open MvPolynomial Finset ShortSpan

set_option Elab.async false
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 1000000000

variable {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (h : residues n 3 = ⟨5,1,0,2⟩)
include hij hj hbad h

theorem small_equations_5102 {G : Biv} (hg : G ≠ 0) (hd : G.totalDegree ≤ 13)
    (hb : ∀ d, (G.coeff d).natAbs ≤ 2^2710) :
    eval ![(n:ℤ),(j:ℤ)] G ≠ 0 :=
  Geo.no_root13 hij hj hbad h Wide.Sweep.checked7 Wide.Sweep.checked8 hg hd hb

theorem product_bound_5102 {S : Finset GridPt} {m : GridPt → ℕ}
    (hg : ∀ p ∈ S, p.1 < 8 ∧ p.2 < 8)
    (ht : (∑ p ∈ S, m p * (m p + 1) / 2) ≤ 104) :
    (∏ p ∈ S, Nat.gcd (n-p.1) (j-p.2) ^ m p)^1000000 ≤ n^13000017 :=
  Geo.product13 hij hj hbad h Wide.Sweep.checked7 Wide.Sweep.checked8 hg ht

theorem no_root_5102 : ¬ TwentyThree.Root13 n j := by
  rintro ⟨G,hg,hd,hb,hz⟩
  exact small_equations_5102 hij hj hbad h hg hd (fun d => (hb d).trans
    (Nat.pow_le_pow_right (by decide) (by decide))) hz

end Erdos699.Peaks.Eight.Quint
