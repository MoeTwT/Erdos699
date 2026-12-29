module

public import Erdos699.EightSingleProfile22

/-! # The last two occupied row orders in degree twenty-two -/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Geo.High.Coupled
open Finset MvPolynomial Slots Nine Solo ShortSpan Residual Quartic025 Conic025 ExtendedContact
set_option Elab.async false
set_option maxHeartbeats 2300000
set_option exponentiation.threshold 2000000000
set_option maxRecDepth 18000

theorem final_pair {n j : ℕ} {F : Biv} {μ : GridPt → ℕ}
    (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩) (c : Extended.Equation n j 4100 F μ)
    (hd : F.totalDegree = 22) (h7 : (occupiedOrders μ).b ≤ 7)
    (h5 : (occupiedOrders μ).c ≤ 5) : False := by
  have hp : Three.placement (residues n 3) := Or.inr (Or.inl hr)
  have h := raw_data hij hj hbad hr c
  have hw := (slot_pack hij hj hbad).trans hr
  have b7 : 674086 ≤ (levels n).b :=
    lower hij hj hbad hp c (p:=3) (t:=1) (v:=843) (b:=387) (S:=7) (L:=674086)
      (by decide) (by decide) (congrArg Quad.b hw) h7 (by rw [hd]; decide +kernel)
  have c5 : 767299 ≤ (levels n).c :=
    lower hij hj hbad hp c (p:=5) (t:=0) (v:=1151) (b:=380) (S:=5) (L:=767299)
      (by decide) (by decide) (congrArg Quad.c hw) h5 (by rw [hd]; decide +kernel)
  exact h.exclude 720 ⟨0,674086,767299,0⟩ (by decide +kernel)
    ⟨Nat.zero_le _,b7,c5,Nat.zero_le _⟩

end Erdos699.Peaks.Eight.Quint.Geo.High.Coupled
