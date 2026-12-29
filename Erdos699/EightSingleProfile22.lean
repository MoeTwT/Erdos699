module

public import Erdos699.EightVariableProfiles22
public import Erdos699.EightResidualCheck
public import Erdos699.EightGenusExtract
public import Erdos699.EightGeoSignedWide22R5767
public import Erdos699.EightGeoSignedWide22R6758
public import Erdos699.EightGeoSignedWide22R6766
public import Erdos699.EightGeoSignedWide22R7757
public import Erdos699.EightGeoSignedWide22R7766
public import Erdos699.EightGeoSignedWide22R8757

/-! # A single remaining degree-twenty-two row vector in placement 5102 -/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Geo.High.Coupled
open Finset MvPolynomial Nine ShortSpan Priced
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 2000000000

theorem oriented {μ : GridPt → ℕ} {F : Biv} {n j : ℕ}
    (hij : 8 < j) (hj : j ≤ n/2) (hn : 2^100000000 ≤ n)
    (hf : Prime F) (hd : F.totalDegree = 22) (hz : eval ![(n:ℤ),(j:ℤ)] F = 0)
    (hm : ∀ p : GridPt, ∀ e : Exp2, e 0 + e 1 < μ p → (shiftAt (center p) F).coeff e = 0)
    (hs : FullRows (sectionOrder μ) 22) (h0 : 3 ≤ sectionOrder μ 0) :
    ∃ (ν : GridPt → ℕ) (u v : Loss), u.code ≤ v.code ∧
      Conditions 36 ν (profile 22 μ) u v ∧ Full18.Possible 22 ν ∧
      ResidualCheck.Necessary 22 ν := by
  have hN : (triangleGrid.filter (fun p => 0 < μ p)).card ≤ 36 :=
    (card_filter_le _ _).trans (show triangleGrid.card ≤ 36 by decide +kernel)
  have hc := conditions hij hj hn hf hd (by decide) hz hm hs hN h0
  have hp := Full18.possible_flip hf hd (by decide) hm (hs 3 (by decide))
  have hr := ResidualCheck.necessary_flip hf hd (by decide) hm
  rcases le_total (Priced.loss 22 μ false).code (Priced.loss 22 μ true).code with h|h
  · exact ⟨_,_,_,h,hc false,hp false,hr false⟩
  · exact ⟨_,_,_,h,hc true,hp true,hr true⟩

theorem last22 {n j : ℕ} {F : Biv} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩) (hf : Prime F) (hd : F.totalDegree = 22)
    (hb : ∀ e, (F.coeff e).natAbs ≤ 2^4000) (hz : eval ![(n:ℤ),(j:ℤ)] F = 0) :
    ∃ (ν : GridPt → ℕ) (u v : Loss), u.code ≤ v.code ∧
      Conditions 36 ν ⟨22,6,7,5,7⟩ u v ∧ Full18.Possible 22 ν ∧
      ResidualCheck.Necessary 22 ν := by
  obtain ⟨μ,hm,hs,ha⟩ := profile22 hij hj hbad hr hf hd hb hz
  have h0 : 3 ≤ sectionOrder μ 0 := by
    have ht : 3 ≤ (occupiedOrders μ).c := by
      rcases ha with h|h|h|h|h|h|h <;> rw [h] <;> decide
    exact ht
  obtain ⟨ν,u,v,ho,hc,hv,hsq⟩ := oriented hij hj (large hij hj hbad) hf hd hz hm hs h0
  have hx : profile 22 μ = ⟨22,(occupiedOrders μ).a,(occupiedOrders μ).b,
      (occupiedOrders μ).c,(occupiedOrders μ).d⟩ := rfl
  rw [hx] at hc
  rcases ha with e|e|e|e|e|e|e <;> rw [e] at hc
  · exact (Full22.complete5767 ho hc).elim
  · exact ⟨ν,u,v,ho,hc,hv,hsq⟩
  · exact (Full22.complete6758 ho hc).elim
  · exact (Full22.complete6766 ho hc hv).elim
  · exact (Full22.complete7757 ho hc hv).elim
  · exact (Full22.complete7766 ho hc).elim
  · exact (Full22.complete8757 ho hc).elim

end Erdos699.Peaks.Eight.Quint.Geo.High.Coupled
