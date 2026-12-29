module

public import Erdos699.EightBalanceWidth
public import Erdos699.EightSweepTest7
public import Erdos699.EightSweepTest8
public import Erdos699.EightWideConclusion
import all Erdos699.EightFiveSection

/-!
# Twenty-three strong marks and a degree-eight obstruction

Both conclusions apply to each of 5102, 2015 and 1025.
The small-equation and product bounds are independent of the number of marks.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint
open ShortSpan Finset MvPolynomial
open Solo (strongCount)

set_option Elab.async false
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 1000000000

variable {n j : ℕ}
variable (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3))
include hij hj hbad hr

theorem no_small_octic {F : Biv} (hf : F ≠ 0) (hd : F.totalDegree ≤ 8)
    (hb : ∀ d, (F.coeff d).natAbs ≤ 2^3000) :
    eval ![(n:ℤ),(j:ℤ)] F ≠ 0 :=
  Balance.small_value hij hj hbad hr Wide.Sweep.checked7 Wide.Sweep.checked8 hf hd hb

theorem octic_weight_bound {S : Finset GridPt} {m : GridPt → ℕ} {k : ℕ}
    (hk : k ≤ 8) (hg : ∀ p ∈ S, p.1 < 8 ∧ p.2 < 8)
    (ht : (∑ p ∈ S, m p * (m p + 1) / 2) < Multi.triangle k) :
    (∏ p ∈ S, Nat.gcd (n-p.1) (j-p.2) ^ m p)^1000000 ≤ n^(1000000*k+10) :=
  Balance.weight_bound hij hj hbad hr Wide.Sweep.checked7 Wide.Sweep.checked8 hk hg ht

theorem not_twenty_two : strongCount n j ≠ 22 :=
  Balance.exclude_twenty_two hij hj hbad hr Wide.Sweep.checked7 Wide.Sweep.checked8

theorem twenty_three_strong : 23 ≤ strongCount n j :=
  Nat.lt_of_le_of_ne (twenty_two_strong hij hj hbad hr) (not_twenty_two hij hj hbad hr).symm

omit hr in
theorem not_twenty_two_5102 (h : residues n 3 = ⟨5,1,0,2⟩) : strongCount n j ≠ 22 :=
  not_twenty_two hij hj hbad (Or.inr (Or.inl h))

end Erdos699.Peaks.Eight.Quint
