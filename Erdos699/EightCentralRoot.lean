module

public import Erdos699.EightCentralFactor
public import Erdos699.EightCentralScore
public import Erdos699.EightCentralSix

/-! # A prime equation of degree at most twenty-seven from three marks on row six -/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Geo.High
open MvPolynomial Finset Solo ShortSpan TwentyFive
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 1000000000

theorem central_six_root {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩) (he : (rowPoints n j 6).card = 3) :
    ∃ A : Biv, Prime A ∧ 10 ≤ A.totalDegree ∧ A.totalDegree ≤ 27 ∧
      (∀ e, (A.coeff e).natAbs ≤ 2^4000) ∧ eval ![(n:ℤ),(j:ℤ)] A = 0 := by
  have hc := six_triple hij hj hbad hr he
  refine Raised.twentyseven_of_score hij hj hbad hr (S:=triangleGrid)
    (m:=Projected.Six.jet) ?_ Projected.Six.fees (Projected.Six.high hij hj hbad hr hc)
  intro p hp
  obtain ⟨⟨t,s⟩,h,rfl⟩ := mem_image.mp hp
  obtain ⟨ht,hs⟩ := mem_sigma.mp h
  exact ⟨mem_range.mp ht,(Nat.le_of_lt_succ (mem_range.mp hs)).trans_lt (mem_range.mp ht)⟩

end Erdos699.Peaks.Eight.Quint.Geo.High
