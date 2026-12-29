module

public import Erdos699.EightBalanceReduction
import all Erdos699.EightFiveSection

/-!
# From small equations to simultaneous bounds for products of gcds

The grid in the second statement can be any subset of the square.
There is no restriction on the number of strong marks.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Balance
open MvPolynomial Finset ShortSpan Wide

set_option Elab.async false
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 1000000000

variable {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3))
    (h7 : Sweep.verified 7) (h8 : Sweep.verified 8)
include hij hj hbad hr h7 h8

theorem small_value {F : Biv} (hf : F ≠ 0) (hd : F.totalDegree ≤ 8)
    (hb : ∀ d, (F.coeff d).natAbs ≤ 2^3000) :
    eval ![(n:ℤ),(j:ℤ)] F ≠ 0 := by
  intro hz
  obtain ⟨A,μ,c,hA⟩ := curve_of_root hij hj hbad hf ⟨hd.trans (by decide),hb⟩ hz
    (fun _ => quintic_zero hij hj hbad hr)
  exact low_exclusion hij hj hbad hr h7 h8 c (hA.trans hd)

theorem weight_bound {S : Finset GridPt} {m : GridPt → ℕ} {k : ℕ}
    (hk : k ≤ 8) (hg : ∀ p ∈ S, p.1 < 8 ∧ p.2 < 8)
    (ht : (∑ p ∈ S, m p * (m p + 1) / 2) < Multi.triangle k) :
    (∏ p ∈ S, Nat.gcd (n-p.1) (j-p.2) ^ m p)^1000000 ≤ n^(1000000*k+10) := by
  by_contra! h
  obtain ⟨F,hf,hd,hb,_,_,hz⟩ := weighted_decic_root_exists (m:=m) (T:=∅)
    (PeakBoundary.triple_large hij hj hbad hr) (by omega : 8 ≤ j) (by omega : j ≤ n)
    (hk.trans (by decide : 8 ≤ 10)) hg (by simpa using ht) h
  exact small_value hij hj hbad hr h7 h8 hf (hd.trans hk) hb hz

end Erdos699.Peaks.Eight.Quint.Balance
