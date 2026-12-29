module

public import Erdos699.EightVariablePrice22
public import Erdos699.EightExtendedCases

/-! # Coupled contact estimates in degree 26 -/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Geo.High.Coupled
open Finset MvPolynomial Slots Nine Solo ShortSpan Residual Quartic025 Conic025 ExtendedContact
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 2000000000

set_option maxRecDepth 20000

def Cuts26 (m : Quad) : Prop :=
  (m.a ≤ 6 → m.d ≤ 8 → False) ∧
  (m.a ≤ 8 → m.b ≤ 7 → False) ∧
  (m.b ≤ 5 → m.c ≤ 10 → False) ∧
  (m.c ≤ 11 → m.d ≤ 4 → False)

theorem cuts26 {n j : ℕ} {F : Biv} {μ : GridPt → ℕ}
    (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩) (c : Extended.Equation n j 4100 F μ)
    (hd : F.totalDegree = 26) : Cuts26 (occupiedOrders μ) := by
  have hp : Three.placement (residues n 3) := Or.inr (Or.inl hr)
  have h := raw_data hij hj hbad hr c
  have hw := (slot_pack hij hj hbad).trans hr
  have a6 (h : (occupiedOrders μ).a ≤ 6) : 755121 ≤ (levels n).a :=
    lower hij hj hbad hp c (p:=2) (t:=5) (v:=571) (b:=252) (S:=6) (L:=755121)
      (by decide) (by decide) (congrArg Quad.a hw) h (by rw [hd]; decide +kernel)
  have d8 (h : (occupiedOrders μ).d ≤ 8) : 682664 ≤ (levels n).d :=
    lower hij hj hbad hp c (p:=7) (t:=2) (v:=828) (b:=375) (S:=8) (L:=682664)
      (by decide) (by decide) (congrArg Quad.d hw) h (by rw [hd]; decide +kernel)
  have a8 (h : (occupiedOrders μ).a ≤ 8) : 678332 ≤ (levels n).a :=
    lower hij hj hbad hp c (p:=2) (t:=5) (v:=593) (b:=303) (S:=8) (L:=678332)
      (by decide) (by decide) (congrArg Quad.a hw) h (by rw [hd]; decide +kernel)
  have b7 (h : (occupiedOrders μ).b ≤ 7) : 722976 ≤ (levels n).b :=
    lower hij hj hbad hp c (p:=3) (t:=1) (v:=1010) (b:=392) (S:=7) (L:=722976)
      (by decide) (by decide) (congrArg Quad.b hw) h (by rw [hd]; decide +kernel)
  have b5 (h : (occupiedOrders μ).b ≤ 5) : 799601 ≤ (levels n).b :=
    lower hij hj hbad hp c (p:=3) (t:=1) (v:=1182) (b:=349) (S:=5) (L:=799601)
      (by decide) (by decide) (congrArg Quad.b hw) h (by rw [hd]; decide +kernel)
  have c10 (h : (occupiedOrders μ).c ≤ 10) : 610996 ≤ (levels n).c :=
    lower hij hj hbad hp c (p:=5) (t:=0) (v:=1102) (b:=541) (S:=10) (L:=610996)
      (by decide) (by decide) (congrArg Quad.c hw) h (by rw [hd]; decide +kernel)
  have c11 (h : (occupiedOrders μ).c ≤ 11) : 572898 ≤ (levels n).c :=
    lower hij hj hbad hp c (p:=5) (t:=0) (v:=1020) (b:=548) (S:=11) (L:=572898)
      (by decide) (by decide) (congrArg Quad.c hw) h (by rw [hd]; decide +kernel)
  have d4 (h : (occupiedOrders μ).d ≤ 4) : 836235 ≤ (levels n).d :=
    lower hij hj hbad hp c (p:=7) (t:=2) (v:=836) (b:=249) (S:=4) (L:=836235)
      (by decide) (by decide) (congrArg Quad.d hw) h (by rw [hd]; decide +kernel)
  refine ⟨?_,?_,?_,?_⟩
  · intro ha hd
    exact h.exclude 58 ⟨755121,0,0,682664⟩ (by decide +kernel)
      ⟨a6 ha,Nat.zero_le _,Nat.zero_le _,d8 hd⟩
  · intro ha hb
    exact h.exclude 696 ⟨678332,722976,0,0⟩ (by decide +kernel)
      ⟨a8 ha,b7 hb,Nat.zero_le _,Nat.zero_le _⟩
  · intro hb hc
    exact h.exclude 30 ⟨0,799601,610996,0⟩ (by decide +kernel)
      ⟨Nat.zero_le _,b5 hb,c10 hc,Nat.zero_le _⟩
  · intro hc hd
    exact h.exclude 96 ⟨0,0,572898,836235⟩ (by decide +kernel)
      ⟨Nat.zero_le _,Nat.zero_le _,c11 hc,d4 hd⟩

def Vectors26 (m : Quad) : Prop :=
  m = ⟨6,8,7,9⟩ ∨
  m = ⟨7,8,7,8⟩ ∨
  m = ⟨7,8,7,7⟩ ∨
  m = ⟨7,9,7,7⟩ ∨
  m = ⟨8,8,7,7⟩ ∨
  m = ⟨9,8,7,7⟩ ∨
  m = ⟨7,9,6,8⟩ ∨
  m = ⟨8,9,6,8⟩ ∨
  m = ⟨9,7,8,7⟩ ∨
  m = ⟨9,5,11,5⟩

theorem vectors26 {m : Quad} (ho : Extended.Orders 26 m) (h : Cuts26 m)
    (h₁ : 33*m.a + 77*m.b + 91*m.c + 58*m.d ≤ 76*26)
    (h₂ : 55*m.a + 116*m.b + 110*m.c + 101*m.d ≤ 116*26) : Vectors26 m := by
  obtain ⟨a,b,c,d⟩ := m
  simp only [Extended.Orders, Quad.LE, Cuts26, Vectors26, Quad.mk.injEq] at *
  obtain ⟨h0,h1,h2,h3⟩ := h
  rcases ho with h'|h'|h'|h'|h'|h'|h'
  · by_cases ha6 : a ≤ 6
    · by_cases hd8 : d ≤ 8
      · exact (h0 (by omega) (by omega)).elim
      · refine Or.inl ?_
        omega
    · refine Or.inr (Or.inl ?_)
      omega
  · by_cases ha7 : a ≤ 7
    · by_cases hb8 : b ≤ 8
      · by_cases hd7 : d ≤ 7
        · refine Or.inr (Or.inr (Or.inl ?_))
          omega
        · refine Or.inr (Or.inl ?_)
          omega
      · refine Or.inr (Or.inr (Or.inr (Or.inl ?_)))
        omega
    · by_cases ha8 : a ≤ 8
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))
        omega
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))
        omega
  · by_cases ha7 : a ≤ 7
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))))
      omega
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))))
      omega
  · by_cases ha8 : a ≤ 8
    · exact (h1 (by omega) (by omega)).elim
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))))))
      omega
  · exact (h2 (by omega) (by omega)).elim
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (?_)))))))))
    omega
  · exact (h3 (by omega) (by omega)).elim

end Erdos699.Peaks.Eight.Quint.Geo.High.Coupled
