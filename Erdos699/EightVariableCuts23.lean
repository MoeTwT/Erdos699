module

public import Erdos699.EightVariablePrice22
public import Erdos699.EightExtendedCases

/-! # Coupled contact estimates in degree 23 -/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Geo.High.Coupled
open Finset MvPolynomial Slots Nine Solo ShortSpan Residual Quartic025 Conic025 ExtendedContact
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 2000000000

set_option maxRecDepth 20000

def Cuts23 (m : Quad) : Prop :=
  (m.a ≤ 5 → m.c ≤ 6 → False) ∧
  (m.a ≤ 6 → m.d ≤ 6 → False) ∧
  (m.c ≤ 5 → m.d ≤ 7 → False) ∧
  (m.a ≤ 6 → m.c ≤ 5 → False) ∧
  (m.b ≤ 8 → m.c ≤ 4 → False) ∧
  (m.a ≤ 8 → m.b ≤ 4 → m.d ≤ 4 → False)

theorem cuts23 {n j : ℕ} {F : Biv} {μ : GridPt → ℕ}
    (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩) (c : Extended.Equation n j 4100 F μ)
    (hd : F.totalDegree = 23) : Cuts23 (occupiedOrders μ) := by
  have hp : Three.placement (residues n 3) := Or.inr (Or.inl hr)
  have h := raw_data hij hj hbad hr c
  have hw := (slot_pack hij hj hbad).trans hr
  have a5 (h : (occupiedOrders μ).a ≤ 5) : 768387 ≤ (levels n).a :=
    lower hij hj hbad hp c (p:=2) (t:=5) (v:=539) (b:=237) (S:=5) (L:=768387)
      (by decide) (by decide) (congrArg Quad.a hw) h (by rw [hd]; decide +kernel)
  have c6 (h : (occupiedOrders μ).c ≤ 6) : 733857 ≤ (levels n).c :=
    lower hij hj hbad hp c (p:=5) (t:=0) (v:=1134) (b:=414) (S:=6) (L:=733857)
      (by decide) (by decide) (congrArg Quad.c hw) h (by rw [hd]; decide +kernel)
  have a6 (h : (occupiedOrders μ).a ≤ 6) : 724914 ≤ (levels n).a :=
    lower hij hj hbad hp c (p:=2) (t:=5) (v:=530) (b:=258) (S:=6) (L:=724914)
      (by decide) (by decide) (congrArg Quad.a hw) h (by rw [hd]; decide +kernel)
  have d6 (h : (occupiedOrders μ).d ≤ 6) : 729243 ≤ (levels n).d :=
    lower hij hj hbad hp c (p:=7) (t:=2) (v:=701) (b:=302) (S:=6) (L:=729243)
      (by decide) (by decide) (congrArg Quad.d hw) h (by rw [hd]; decide +kernel)
  have c5 (h : (occupiedOrders μ).c ≤ 5) : 777159 ≤ (levels n).c :=
    lower hij hj hbad hp c (p:=5) (t:=0) (v:=1193) (b:=378) (S:=5) (L:=777159)
      (by decide) (by decide) (congrArg Quad.c hw) h (by rw [hd]; decide +kernel)
  have d7 (h : (occupiedOrders μ).d ≤ 7) : 685897 ≤ (levels n).d :=
    lower hij hj hbad hp c (p:=7) (t:=2) (v:=706) (b:=334) (S:=7) (L:=685897)
      (by decide) (by decide) (congrArg Quad.d hw) h (by rw [hd]; decide +kernel)
  have b8 (h : (occupiedOrders μ).b ≤ 8) : 644572 ≤ (levels n).b :=
    lower hij hj hbad hp c (p:=3) (t:=1) (v:=832) (b:=408) (S:=8) (L:=644572)
      (by decide) (by decide) (congrArg Quad.b hw) h (by rw [hd]; decide +kernel)
  have c4 (h : (occupiedOrders μ).c ≤ 4) : 820478 ≤ (levels n).c :=
    lower hij hj hbad hp c (p:=5) (t:=0) (v:=1314) (b:=348) (S:=4) (L:=820478)
      (by decide) (by decide) (congrArg Quad.c hw) h (by rw [hd]; decide +kernel)
  have a8 (h : (occupiedOrders μ).a ≤ 8) : 638123 ≤ (levels n).a :=
    lower hij hj hbad hp c (p:=2) (t:=5) (v:=527) (b:=303) (S:=8) (L:=638123)
      (by decide) (by decide) (congrArg Quad.a hw) h (by rw [hd]; decide +kernel)
  have b4 (h : (occupiedOrders μ).b ≤ 4) : 817931 ≤ (levels n).b :=
    lower hij hj hbad hp c (p:=3) (t:=1) (v:=1010) (b:=296) (S:=4) (L:=817931)
      (by decide) (by decide) (congrArg Quad.b hw) h (by rw [hd]; decide +kernel)
  have d4 (h : (occupiedOrders μ).d ≤ 4) : 816089 ≤ (levels n).d :=
    lower hij hj hbad hp c (p:=7) (t:=2) (v:=728) (b:=246) (S:=4) (L:=816089)
      (by decide) (by decide) (congrArg Quad.d hw) h (by rw [hd]; decide +kernel)
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro ha hc
    exact h.exclude 2 ⟨768387,0,733857,0⟩ (by decide +kernel)
      ⟨a5 ha,Nat.zero_le _,c6 hc,Nat.zero_le _⟩
  · intro ha hd
    exact h.exclude 58 ⟨724914,0,0,729243⟩ (by decide +kernel)
      ⟨a6 ha,Nat.zero_le _,Nat.zero_le _,d6 hd⟩
  · intro hc hd
    exact h.exclude 27 ⟨0,0,777159,685897⟩ (by decide +kernel)
      ⟨Nat.zero_le _,Nat.zero_le _,c5 hc,d7 hd⟩
  · intro ha hc
    exact h.exclude 38 ⟨724914,0,777159,0⟩ (by decide +kernel)
      ⟨a6 ha,Nat.zero_le _,c5 hc,Nat.zero_le _⟩
  · intro hb hc
    exact h.exclude 42 ⟨0,644572,820478,0⟩ (by decide +kernel)
      ⟨Nat.zero_le _,b8 hb,c4 hc,Nat.zero_le _⟩
  · intro ha hb hd
    exact h.exclude 160 ⟨638123,817931,0,816089⟩ (by decide +kernel)
      ⟨a8 ha,b4 hb,Nat.zero_le _,d4 hd⟩

def Vectors23 (m : Quad) : Prop :=
  m = ⟨6,7,6,8⟩ ∨
  m = ⟨6,7,6,7⟩ ∨
  m = ⟨7,7,6,7⟩ ∨
  m = ⟨9,4,10,4⟩ ∨
  m = ⟨8,6,7,6⟩ ∨
  m = ⟨9,6,7,6⟩

theorem vectors23 {m : Quad} (ho : Extended.Orders 23 m) (h : Cuts23 m)
    (h₁ : 33*m.a + 77*m.b + 91*m.c + 58*m.d ≤ 76*23)
    (h₂ : 55*m.a + 116*m.b + 110*m.c + 101*m.d ≤ 116*23) : Vectors23 m := by
  obtain ⟨a,b,c,d⟩ := m
  simp only [Extended.Orders, Quad.LE, Cuts23, Vectors23, Quad.mk.injEq] at *
  obtain ⟨h0,h1,h2,h3,h4,h5⟩ := h
  rcases ho with h'|h'|h'|h'|h'|h'|h'
  · by_cases ha5 : a ≤ 5
    · exact (h0 (by omega) (by omega)).elim
    · refine Or.inl ?_
      omega
  · by_cases ha6 : a ≤ 6
    · by_cases hd7 : d ≤ 7
      · refine Or.inr (Or.inl ?_)
        omega
      · refine Or.inl ?_
        omega
    · refine Or.inr (Or.inr (Or.inl ?_))
      omega
  · exact (h1 (by omega) (by omega)).elim
  · by_cases ha6 : a ≤ 6
    · exact (h3 (by omega) (by omega)).elim
    · exact (h2 (by omega) (by omega)).elim
  · exact (h4 (by omega) (by omega)).elim
  · by_cases ha8 : a ≤ 8
    · exact (h5 (by omega) (by omega) (by omega)).elim
    · refine Or.inr (Or.inr (Or.inr (Or.inl ?_)))
      omega
  · by_cases ha8 : a ≤ 8
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))
      omega
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (?_)))))
      omega

end Erdos699.Peaks.Eight.Quint.Geo.High.Coupled
