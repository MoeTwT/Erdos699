module

public import Erdos699.EightVariablePrice22
public import Erdos699.EightExtendedCases

/-! # Coupled contact estimates in degree 25 -/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Geo.High.Coupled
open Finset MvPolynomial Slots Nine Solo ShortSpan Residual Quartic025 Conic025 ExtendedContact
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 2000000000

set_option maxRecDepth 20000

def Cuts25 (m : Quad) : Prop :=
  (m.b ≤ 7 → m.c ≤ 7 → False) ∧
  (m.c ≤ 10 → m.d ≤ 5 → False) ∧
  (m.a ≤ 8 → m.b ≤ 5 → m.d ≤ 4 → False) ∧
  (m.b ≤ 6 → m.c ≤ 8 → False) ∧
  (m.c ≤ 4 → m.d ≤ 9 → False)

theorem cuts25 {n j : ℕ} {F : Biv} {μ : GridPt → ℕ}
    (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩) (c : Extended.Equation n j 4100 F μ)
    (hd : F.totalDegree = 25) : Cuts25 (occupiedOrders μ) := by
  have hp : Three.placement (residues n 3) := Or.inr (Or.inl hr)
  have h := raw_data hij hj hbad hr c
  have hw := (slot_pack hij hj hbad).trans hr
  have b7 (h : (occupiedOrders μ).b ≤ 7) : 712192 ≤ (levels n).b :=
    lower hij hj hbad hp c (p:=3) (t:=1) (v:=920) (b:=377) (S:=7) (L:=712192)
      (by decide) (by decide) (congrArg Quad.b hw) h (by rw [hd]; decide +kernel)
  have c7 (h : (occupiedOrders μ).c ≤ 7) : 714842 ≤ (levels n).c :=
    lower hij hj hbad hp c (p:=5) (t:=0) (v:=1153) (b:=441) (S:=7) (L:=714842)
      (by decide) (by decide) (congrArg Quad.c hw) h (by rw [hd]; decide +kernel)
  have c10 (h : (occupiedOrders μ).c ≤ 10) : 595696 ≤ (levels n).c :=
    lower hij hj hbad hp c (p:=5) (t:=0) (v:=1038) (b:=532) (S:=10) (L:=595696)
      (by decide) (by decide) (congrArg Quad.c hw) h (by rw [hd]; decide +kernel)
  have d5 (h : (occupiedOrders μ).d ≤ 5) : 790063 ≤ (levels n).d :=
    lower hij hj hbad hp c (p:=7) (t:=2) (v:=771) (b:=274) (S:=5) (L:=790063)
      (by decide) (by decide) (congrArg Quad.d hw) h (by rw [hd]; decide +kernel)
  have a8 (h : (occupiedOrders μ).a ≤ 8) : 665967 ≤ (levels n).a :=
    lower hij hj hbad hp c (p:=2) (t:=5) (v:=577) (b:=305) (S:=8) (L:=665967)
      (by decide) (by decide) (congrArg Quad.a hw) h (by rw [hd]; decide +kernel)
  have b5 (h : (occupiedOrders μ).b ≤ 5) : 791984 ≤ (levels n).b :=
    lower hij hj hbad hp c (p:=3) (t:=1) (v:=956) (b:=311) (S:=5) (L:=791984)
      (by decide) (by decide) (congrArg Quad.b hw) h (by rw [hd]; decide +kernel)
  have d4 (h : (occupiedOrders μ).d ≤ 4) : 830010 ≤ (levels n).d :=
    lower hij hj hbad hp c (p:=7) (t:=2) (v:=823) (b:=252) (S:=4) (L:=830010)
      (by decide) (by decide) (congrArg Quad.d hw) h (by rw [hd]; decide +kernel)
  have b6 (h : (occupiedOrders μ).b ≤ 6) : 752060 ≤ (levels n).b :=
    lower hij hj hbad hp c (p:=3) (t:=1) (v:=935) (b:=344) (S:=6) (L:=752060)
      (by decide) (by decide) (congrArg Quad.b hw) h (by rw [hd]; decide +kernel)
  have c8 (h : (occupiedOrders μ).c ≤ 8) : 675087 ≤ (levels n).c :=
    lower hij hj hbad hp c (p:=5) (t:=0) (v:=1178) (b:=495) (S:=8) (L:=675087)
      (by decide) (by decide) (congrArg Quad.c hw) h (by rw [hd]; decide +kernel)
  have c4 (h : (occupiedOrders μ).c ≤ 4) : 834389 ≤ (levels n).c :=
    lower hij hj hbad hp c (p:=5) (t:=0) (v:=1352) (b:=336) (S:=4) (L:=834389)
      (by decide) (by decide) (congrArg Quad.c hw) h (by rw [hd]; decide +kernel)
  have d9 (h : (occupiedOrders μ).d ≤ 9) : 630427 ≤ (levels n).d :=
    lower hij hj hbad hp c (p:=7) (t:=2) (v:=792) (b:=405) (S:=9) (L:=630427)
      (by decide) (by decide) (congrArg Quad.d hw) h (by rw [hd]; decide +kernel)
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro hb hc
    exact h.exclude 55 ⟨0,712192,714842,0⟩ (by decide +kernel)
      ⟨Nat.zero_le _,b7 hb,c7 hc,Nat.zero_le _⟩
  · intro hc hd
    exact h.exclude 128 ⟨0,0,595696,790063⟩ (by decide +kernel)
      ⟨Nat.zero_le _,Nat.zero_le _,c10 hc,d5 hd⟩
  · intro ha hb hd
    exact h.exclude 161 ⟨665967,791984,0,830010⟩ (by decide +kernel)
      ⟨a8 ha,b5 hb,Nat.zero_le _,d4 hd⟩
  · intro hb hc
    exact h.exclude 669 ⟨0,752060,675087,0⟩ (by decide +kernel)
      ⟨Nat.zero_le _,b6 hb,c8 hc,Nat.zero_le _⟩
  · intro hc hd
    exact h.exclude 49 ⟨0,0,834389,630427⟩ (by decide +kernel)
      ⟨Nat.zero_le _,Nat.zero_le _,c4 hc,d9 hd⟩

def Vectors25 (m : Quad) : Prop :=
  m = ⟨5,8,7,8⟩ ∨
  m = ⟨6,8,6,8⟩ ∨
  m = ⟨6,8,6,9⟩ ∨
  m = ⟨7,8,6,8⟩ ∨
  m = ⟨8,8,6,8⟩ ∨
  m = ⟨7,8,7,7⟩ ∨
  m = ⟨7,9,5,8⟩ ∨
  m = ⟨8,9,5,8⟩

theorem vectors25 {m : Quad} (ho : Extended.Orders 25 m) (h : Cuts25 m)
    (h₁ : 33*m.a + 77*m.b + 91*m.c + 58*m.d ≤ 76*25)
    (h₂ : 55*m.a + 116*m.b + 110*m.c + 101*m.d ≤ 116*25) : Vectors25 m := by
  obtain ⟨a,b,c,d⟩ := m
  simp only [Extended.Orders, Quad.LE, Cuts25, Vectors25, Quad.mk.injEq] at *
  obtain ⟨h0,h1,h2,h3,h4⟩ := h
  rcases ho with h'|h'|h'|h'|h'|h'|h'|h'|h'
  · refine Or.inl ?_
    omega
  · exact (h0 (by omega) (by omega)).elim
  · by_cases ha6 : a ≤ 6
    · by_cases hd8 : d ≤ 8
      · refine Or.inr (Or.inl ?_)
        omega
      · refine Or.inr (Or.inr (Or.inl ?_))
        omega
    · by_cases ha7 : a ≤ 7
      · refine Or.inr (Or.inr (Or.inr (Or.inl ?_)))
        omega
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))
        omega
  · by_cases ha7 : a ≤ 7
    · by_cases hb7 : b ≤ 7
      · exact (h0 (by omega) (by omega)).elim
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))
        omega
    · exact (h0 (by omega) (by omega)).elim
  · by_cases ha7 : a ≤ 7
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))))
      omega
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (?_)))))))
      omega
  · exact (h1 (by omega) (by omega)).elim
  · exact (h2 (by omega) (by omega) (by omega)).elim
  · exact (h3 (by omega) (by omega)).elim
  · exact (h4 (by omega) (by omega)).elim

end Erdos699.Peaks.Eight.Quint.Geo.High.Coupled
