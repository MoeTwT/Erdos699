module

public import Erdos699.EightVariablePrice22
public import Erdos699.EightExtendedCases

/-! # Coupled contact estimates in degree 24 -/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Geo.High.Coupled
open Finset MvPolynomial Slots Nine Solo ShortSpan Residual Quartic025 Conic025 ExtendedContact
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 2000000000

set_option maxRecDepth 20000

def Cuts24 (m : Quad) : Prop :=
  (m.a ≤ 6 → m.d ≤ 7 → False) ∧
  (m.c ≤ 9 → m.d ≤ 6 → False) ∧
  (m.c ≤ 10 → m.d ≤ 4 → False)

theorem cuts24 {n j : ℕ} {F : Biv} {μ : GridPt → ℕ}
    (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩) (c : Extended.Equation n j 4100 F μ)
    (hd : F.totalDegree = 24) : Cuts24 (occupiedOrders μ) := by
  have hp : Three.placement (residues n 3) := Or.inr (Or.inl hr)
  have h := raw_data hij hj hbad hr c
  have hw := (slot_pack hij hj hbad).trans hr
  have a6 (h : (occupiedOrders μ).a ≤ 6) : 735754 ≤ (levels n).a :=
    lower hij hj hbad hp c (p:=2) (t:=5) (v:=548) (b:=257) (S:=6) (L:=735754)
      (by decide) (by decide) (congrArg Quad.a hw) h (by rw [hd]; decide +kernel)
  have d7 (h : (occupiedOrders μ).d ≤ 7) : 698533 ≤ (levels n).d :=
    lower hij hj hbad hp c (p:=7) (t:=2) (v:=729) (b:=332) (S:=7) (L:=698533)
      (by decide) (by decide) (congrArg Quad.d hw) h (by rw [hd]; decide +kernel)
  have c9 (h : (occupiedOrders μ).c ≤ 9) : 620432 ≤ (levels n).c :=
    lower hij hj hbad hp c (p:=5) (t:=0) (v:=1082) (b:=523) (S:=9) (L:=620432)
      (by decide) (by decide) (congrArg Quad.c hw) h (by rw [hd]; decide +kernel)
  have d6 (h : (occupiedOrders μ).d ≤ 6) : 740087 ≤ (levels n).d :=
    lower hij hj hbad hp c (p:=7) (t:=2) (v:=788) (b:=317) (S:=6) (L:=740087)
      (by decide) (by decide) (congrArg Quad.d hw) h (by rw [hd]; decide +kernel)
  have c10 (h : (occupiedOrders μ).c ≤ 10) : 579144 ≤ (levels n).c :=
    lower hij hj hbad hp c (p:=5) (t:=0) (v:=971) (b:=521) (S:=10) (L:=579144)
      (by decide) (by decide) (congrArg Quad.c hw) h (by rw [hd]; decide +kernel)
  have d4 (h : (occupiedOrders μ).d ≤ 4) : 823299 ≤ (levels n).d :=
    lower hij hj hbad hp c (p:=7) (t:=2) (v:=820) (b:=257) (S:=4) (L:=823299)
      (by decide) (by decide) (congrArg Quad.d hw) h (by rw [hd]; decide +kernel)
  refine ⟨?_,?_,?_⟩
  · intro ha hd
    exact h.exclude 16 ⟨735754,0,0,698533⟩ (by decide +kernel)
      ⟨a6 ha,Nat.zero_le _,Nat.zero_le _,d7 hd⟩
  · intro hc hd
    exact h.exclude 48 ⟨0,0,620432,740087⟩ (by decide +kernel)
      ⟨Nat.zero_le _,Nat.zero_le _,c9 hc,d6 hd⟩
  · intro hc hd
    exact h.exclude 709 ⟨0,0,579144,823299⟩ (by decide +kernel)
      ⟨Nat.zero_le _,Nat.zero_le _,c10 hc,d4 hd⟩

def Vectors24 (m : Quad) : Prop :=
  m = ⟨5,7,7,8⟩ ∨
  m = ⟨7,7,7,7⟩ ∨
  m = ⟨6,8,6,8⟩ ∨
  m = ⟨7,8,6,7⟩ ∨
  m = ⟨7,9,4,9⟩

theorem vectors24 {m : Quad} (ho : Extended.Orders 24 m) (h : Cuts24 m)
    (h₁ : 33*m.a + 77*m.b + 91*m.c + 58*m.d ≤ 76*24)
    (h₂ : 55*m.a + 116*m.b + 110*m.c + 101*m.d ≤ 116*24) : Vectors24 m := by
  obtain ⟨a,b,c,d⟩ := m
  simp only [Extended.Orders, Quad.LE, Cuts24, Vectors24, Quad.mk.injEq] at *
  obtain ⟨h0,h1,h2⟩ := h
  rcases ho with h'|h'|h'|h'|h'|h'|h'
  · refine Or.inl ?_
    omega
  · by_cases ha6 : a ≤ 6
    · exact (h0 (by omega) (by omega)).elim
    · refine Or.inr (Or.inl ?_)
      omega
  · by_cases ha6 : a ≤ 6
    · by_cases hd7 : d ≤ 7
      · exact (h0 (by omega) (by omega)).elim
      · refine Or.inr (Or.inr (Or.inl ?_))
        omega
    · refine Or.inr (Or.inr (Or.inr (Or.inl ?_)))
      omega
  · refine Or.inr (Or.inr (Or.inr (Or.inr (?_))))
    omega
  · exact (h1 (by omega) (by omega)).elim
  · exact (h2 (by omega) (by omega)).elim
  · exact (h1 (by omega) (by omega)).elim

end Erdos699.Peaks.Eight.Quint.Geo.High.Coupled
