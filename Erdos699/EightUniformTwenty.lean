module

public import Erdos699.EightLargeReject
public import Erdos699.EightRaisedCap25
public import Erdos699.EightRaisedComplete
public import Erdos699.EightHeightLarge

/-!
# Uniform nonvanishing through degree twenty for placement 5102

The degree bound applies to every support. The second interpolation
also bounds weighted scores in degrees twenty-one through thirty-five.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Geo.High
open Finset MvPolynomial ShortSpan Nine Solo TwentyThree
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 2000000000

variable {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩)
include hij hj hbad hr

theorem reject_twenty {F : Biv} {μ : GridPt → ℕ} (c : Equation n j 4100 F μ) : False :=
  large_reject hij hj hbad hr
    (CyclicEight.high_height_large hij hj hbad (Or.inr (Or.inl hr))) c

theorem degree_twenty {G : Biv} (hg : G ≠ 0) (hd : G.totalDegree ≤ 20)
    (hb : ∀ e, (G.coeff e).natAbs ≤ 2^3840) : eval ![(n:ℤ),(j:ℤ)] G ≠ 0 := by
  intro hz
  obtain ⟨F,μ,c,_⟩ := of_root hij hj hbad (Or.inr (Or.inl hr)) hg hd hb hz
  exact reject_twenty hij hj hbad hr c

theorem raised_cap {k : ℕ} (hk : 21 ≤ k) (hu : k ≤ 35)
    (m : GridPt → ℕ) (hw : (∑ p ∈ points n j, m p * (m p + 1) / 2) ≤ 21*k-190) :
    (∑ p ∈ points n j, m p * score n j p) ≤ 1000000*k+136 := by
  by_contra! h
  obtain ⟨F,hf,hd,ht,hz⟩ := full_raised_score hij hj hbad (Or.inr (Or.inl hr)) hk hu m hw h
  obtain ⟨μ,c⟩ := bounded_prime hij hj hbad hr hf (Nat.le_of_lt_succ hd) ht hz
  exact reject_twenty hij hj hbad hr c

end Erdos699.Peaks.Eight.Quint.Geo.High
