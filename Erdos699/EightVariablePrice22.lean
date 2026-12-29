module

public import Erdos699.EightVariableData

/-!
# Four exclusions for the full orders in degree twenty-two

The four free rows use the same orders in all seven tests. Bounds for
the other row depend only on its index and a proposed order ceiling.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Geo.High.Coupled
open Finset MvPolynomial Slots Nine Solo ShortSpan Residual Quartic025 Conic025 ExtendedContact
set_option Elab.async false
set_option maxHeartbeats 2300000
set_option exponentiation.threshold 2000000000
set_option maxRecDepth 18000

def Restrictions (m : Quad) : Prop :=
  (m.a ≤ 6 → m.c ≤ 4 → False) ∧
  (m.a ≤ 7 → m.b ≤ 5 → False) ∧
  (m.c ≤ 4 → m.d ≤ 7 → False) ∧
  (m.b ≤ 4 → m.c ≤ 9 → False)

theorem restrictions {n j : ℕ} {F : Biv} {μ : GridPt → ℕ}
    (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩) (c : Extended.Equation n j 4100 F μ)
    (hd : F.totalDegree = 22) : Restrictions (occupiedOrders μ) := by
  have hp : Three.placement (residues n 3) := Or.inr (Or.inl hr)
  have h := raw_data hij hj hbad hr c
  have hw := (slot_pack hij hj hbad).trans hr
  have a6 (h : (occupiedOrders μ).a ≤ 6) : 713024 ≤ (levels n).a :=
    lower hij hj hbad hp c (p:=2) (t:=5) (v:=508) (b:=258) (S:=6) (L:=713024)
      (by decide) (by decide) (congrArg Quad.a hw) h (by rw [hd]; decide +kernel)
  have a7 (h : (occupiedOrders μ).a ≤ 7) : 667318 ≤ (levels n).a :=
    lower hij hj hbad hp c (p:=2) (t:=5) (v:=402) (b:=246) (S:=7) (L:=667318)
      (by decide) (by decide) (congrArg Quad.a hw) h (by rw [hd]; decide +kernel)
  have b5 (h : (occupiedOrders μ).b ≤ 5) : 764692 ≤ (levels n).b :=
    lower hij hj hbad hp c (p:=3) (t:=1) (v:=930) (b:=331) (S:=5) (L:=764692)
      (by decide) (by decide) (congrArg Quad.b hw) h (by rw [hd]; decide +kernel)
  have b4 (h : (occupiedOrders μ).b ≤ 4) : 810057 ≤ (levels n).b :=
    lower hij hj hbad hp c (p:=3) (t:=1) (v:=847) (b:=273) (S:=4) (L:=810057)
      (by decide) (by decide) (congrArg Quad.b hw) h (by rw [hd]; decide +kernel)
  have c4 (h : (occupiedOrders μ).c ≤ 4) : 812599 ≤ (levels n).c :=
    lower hij hj hbad hp c (p:=5) (t:=0) (v:=1168) (b:=331) (S:=4) (L:=812599)
      (by decide) (by decide) (congrArg Quad.c hw) h (by rw [hd]; decide +kernel)
  have c9 (h : (occupiedOrders μ).c ≤ 9) : 586618 ≤ (levels n).c :=
    lower hij hj hbad hp c (p:=5) (t:=0) (v:=916) (b:=491) (S:=9) (L:=586618)
      (by decide) (by decide) (congrArg Quad.c hw) h (by rw [hd]; decide +kernel)
  have d7 (h : (occupiedOrders μ).d ≤ 7) : 672074 ≤ (levels n).d :=
    lower hij hj hbad hp c (p:=7) (t:=2) (v:=664) (b:=330) (S:=7) (L:=672074)
      (by decide) (by decide) (congrArg Quad.d hw) h (by rw [hd]; decide +kernel)
  refine ⟨fun u v => ?_,fun u v => ?_,fun u v => ?_,fun u v => ?_⟩
  · exact h.exclude 37 ⟨713024,0,812599,0⟩ (by decide +kernel)
      ⟨a6 u,Nat.zero_le _,c4 v,Nat.zero_le _⟩
  · exact h.exclude 78 ⟨667318,764692,0,0⟩ (by decide +kernel)
      ⟨a7 u,b5 v,Nat.zero_le _,Nat.zero_le _⟩
  · exact h.exclude 50 ⟨0,0,812599,672074⟩ (by decide +kernel)
      ⟨Nat.zero_le _,Nat.zero_le _,c4 u,d7 v⟩
  · exact h.exclude 112 ⟨0,810057,586618,0⟩ (by decide +kernel)
      ⟨Nat.zero_le _,b4 u,c9 v,Nat.zero_le _⟩

end Erdos699.Peaks.Eight.Quint.Geo.High.Coupled
