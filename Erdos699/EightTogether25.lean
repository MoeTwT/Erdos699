module

public import Erdos699.EightHigherProfiles
public import Erdos699.EightVariableTogether
public import Erdos699.EightVariableSides25
public import Erdos699.EightHighTotal5102

/-! # Joint obstruction for the two small orders in degree 25 -/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Geo.High.Coupled
open Finset MvPolynomial Slots Nine Solo ShortSpan Residual Quartic025 Conic025 ExtendedContact
set_option Elab.async false
set_option maxHeartbeats 2300000
set_option exponentiation.threshold 2000000000


variable {n j : ℕ} {F : Biv} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩)
include hij hj hbad hr

theorem no6868 {μ : GridPt → ℕ} (c : Extended.Equation n j 4100 F μ)
    (hd : F.totalDegree = 25) (hm : occupiedOrders μ = ⟨6,8,6,8⟩) : False := by
  obtain ⟨ha,hc⟩ := sides25 hij hj hbad hr c hd (by rw [hm])
    (by rw [hm])
  have ht := Together.lower hij hj hbad hr c (m:=⟨6,8,6,8⟩) (v:=⟨523,27,803,27⟩) (b:=456)
    (by rw [hm]; exact ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩) (by rw [hd]; decide +kernel)
  have hs := (PeakBoundary.high_total5102 hij hj hbad hr).1
  clear * - ht ha hc hs
  simp only [Together.charge, Quad.sum] at ht hs
  omega

end Erdos699.Peaks.Eight.Quint.Geo.High.Coupled
