module

public import Erdos699.EightVariablePrice22
public import Erdos699.EightExtendedCases

/-! # Coupled contact estimates in degree 27 -/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Geo.High.Coupled
open Finset MvPolynomial Slots Nine Solo ShortSpan Residual Quartic025 Conic025 ExtendedContact
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 2000000000

set_option maxRecDepth 20000

def Cuts27 (m : Quad) : Prop :=
  (m.a ≤ 5 → m.b ≤ 8 → False) ∧
  (m.a ≤ 6 → m.c ≤ 7 → False) ∧
  (m.a ≤ 7 → m.d ≤ 7 → False) ∧
  (m.c ≤ 6 → m.d ≤ 8 → False) ∧
  (m.b ≤ 5 → m.c ≤ 11 → False) ∧
  (m.b ≤ 7 → m.c ≤ 8 → False) ∧
  (m.a ≤ 10 → m.b ≤ 5 → m.d ≤ 4 → False)

theorem cuts27 {n j : ℕ} {F : Biv} {μ : GridPt → ℕ}
    (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩) (c : Extended.Equation n j 4100 F μ)
    (hd : F.totalDegree = 27) : Cuts27 (occupiedOrders μ) := by
  have hp : Three.placement (residues n 3) := Or.inr (Or.inl hr)
  have h := raw_data hij hj hbad hr c
  have hw := (slot_pack hij hj hbad).trans hr
  have a5 (h : (occupiedOrders μ).a ≤ 5) : 800613 ≤ (levels n).a :=
    lower hij hj hbad hp c (p:=2) (t:=5) (v:=536) (b:=219) (S:=5) (L:=800613)
      (by decide) (by decide) (congrArg Quad.a hw) h (by rw [hd]; decide +kernel)
  have b8 (h : (occupiedOrders μ).b ≤ 8) : 696016 ≤ (levels n).b :=
    lower hij hj hbad hp c (p:=3) (t:=1) (v:=996) (b:=415) (S:=8) (L:=696016)
      (by decide) (by decide) (congrArg Quad.b hw) h (by rw [hd]; decide +kernel)
  have a6 (h : (occupiedOrders μ).a ≤ 6) : 763700 ≤ (levels n).a :=
    lower hij hj hbad hp c (p:=2) (t:=5) (v:=596) (b:=253) (S:=6) (L:=763700)
      (by decide) (by decide) (congrArg Quad.a hw) h (by rw [hd]; decide +kernel)
  have c7 (h : (occupiedOrders μ).c ≤ 7) : 735545 ≤ (levels n).c :=
    lower hij hj hbad hp c (p:=5) (t:=0) (v:=1353) (b:=470) (S:=7) (L:=735545)
      (by decide) (by decide) (congrArg Quad.c hw) h (by rw [hd]; decide +kernel)
  have a7 (h : (occupiedOrders μ).a ≤ 7) : 726724 ≤ (levels n).a :=
    lower hij hj hbad hp c (p:=2) (t:=5) (v:=625) (b:=283) (S:=7) (L:=726724)
      (by decide) (by decide) (congrArg Quad.a hw) h (by rw [hd]; decide +kernel)
  have d7 (h : (occupiedOrders μ).d ≤ 7) : 731007 ≤ (levels n).d :=
    lower hij hj hbad hp c (p:=7) (t:=2) (v:=832) (b:=336) (S:=7) (L:=731007)
      (by decide) (by decide) (congrArg Quad.d hw) h (by rw [hd]; decide +kernel)
  have c6 (h : (occupiedOrders μ).c ≤ 6) : 772421 ≤ (levels n).c :=
    lower hij hj hbad hp c (p:=5) (t:=0) (v:=1423) (b:=436) (S:=6) (L:=772421)
      (by decide) (by decide) (congrArg Quad.c hw) h (by rw [hd]; decide +kernel)
  have d8 (h : (occupiedOrders μ).d ≤ 8) : 694060 ≤ (levels n).d :=
    lower hij hj hbad hp c (p:=7) (t:=2) (v:=836) (b:=368) (S:=8) (L:=694060)
      (by decide) (by decide) (congrArg Quad.d hw) h (by rw [hd]; decide +kernel)
  have b5 (h : (occupiedOrders μ).b ≤ 5) : 806836 ≤ (levels n).b :=
    lower hij hj hbad hp c (p:=3) (t:=1) (v:=1071) (b:=319) (S:=5) (L:=806836)
      (by decide) (by decide) (congrArg Quad.b hw) h (by rw [hd]; decide +kernel)
  have c11 (h : (occupiedOrders μ).c ≤ 11) : 588404 ≤ (levels n).c :=
    lower hij hj hbad hp c (p:=5) (t:=0) (v:=971) (b:=512) (S:=11) (L:=588404)
      (by decide) (by decide) (congrArg Quad.c hw) h (by rw [hd]; decide +kernel)
  have b7 (h : (occupiedOrders μ).b ≤ 7) : 732946 ≤ (levels n).b :=
    lower hij hj hbad hp c (p:=3) (t:=1) (v:=1044) (b:=391) (S:=7) (L:=732946)
      (by decide) (by decide) (congrArg Quad.b hw) h (by rw [hd]; decide +kernel)
  have c8 (h : (occupiedOrders μ).c ≤ 8) : 698702 ≤ (levels n).c :=
    lower hij hj hbad hp c (p:=5) (t:=0) (v:=1287) (b:=500) (S:=8) (L:=698702)
      (by decide) (by decide) (congrArg Quad.c hw) h (by rw [hd]; decide +kernel)
  have a10 (h : (occupiedOrders μ).a ≤ 10) : 615794 ≤ (levels n).a :=
    lower hij hj hbad hp c (p:=2) (t:=5) (v:=577) (b:=334) (S:=10) (L:=615794)
      (by decide) (by decide) (congrArg Quad.a hw) h (by rw [hd]; decide +kernel)
  have d4 (h : (occupiedOrders μ).d ≤ 4) : 841914 ≤ (levels n).d :=
    lower hij hj hbad hp c (p:=7) (t:=2) (v:=923) (b:=258) (S:=4) (L:=841914)
      (by decide) (by decide) (congrArg Quad.d hw) h (by rw [hd]; decide +kernel)
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro ha hb
    exact h.exclude 458 ⟨800613,696016,0,0⟩ (by decide +kernel)
      ⟨a5 ha,b8 hb,Nat.zero_le _,Nat.zero_le _⟩
  · intro ha hc
    exact h.exclude 2 ⟨763700,0,735545,0⟩ (by decide +kernel)
      ⟨a6 ha,Nat.zero_le _,c7 hc,Nat.zero_le _⟩
  · intro ha hd
    exact h.exclude 58 ⟨726724,0,0,731007⟩ (by decide +kernel)
      ⟨a7 ha,Nat.zero_le _,Nat.zero_le _,d7 hd⟩
  · intro hc hd
    exact h.exclude 27 ⟨0,0,772421,694060⟩ (by decide +kernel)
      ⟨Nat.zero_le _,Nat.zero_le _,c6 hc,d8 hd⟩
  · intro hb hc
    exact h.exclude 30 ⟨0,806836,588404,0⟩ (by decide +kernel)
      ⟨Nat.zero_le _,b5 hb,c11 hc,Nat.zero_le _⟩
  · intro hb hc
    exact h.exclude 41 ⟨0,732946,698702,0⟩ (by decide +kernel)
      ⟨Nat.zero_le _,b7 hb,c8 hc,Nat.zero_le _⟩
  · intro ha hb hd
    exact h.exclude 91 ⟨615794,806836,0,841914⟩ (by decide +kernel)
      ⟨a10 ha,b5 hb,Nat.zero_le _,d4 hd⟩

def Vectors27 (m : Quad) : Prop :=
  m = ⟨7,8,7,9⟩ ∨
  m = ⟨8,8,7,9⟩ ∨
  m = ⟨7,8,7,8⟩ ∨
  m = ⟨7,8,8,8⟩ ∨
  m = ⟨7,9,7,8⟩ ∨
  m = ⟨8,8,7,8⟩ ∨
  m = ⟨9,8,7,8⟩ ∨
  m = ⟨10,8,7,8⟩ ∨
  m = ⟨8,8,8,7⟩ ∨
  m = ⟨9,8,8,7⟩ ∨
  m = ⟨7,9,6,9⟩ ∨
  m = ⟨7,9,6,10⟩ ∨
  m = ⟨8,9,6,9⟩ ∨
  m = ⟨8,10,5,9⟩ ∨
  m = ⟨9,10,5,9⟩ ∨
  m = ⟨9,6,11,5⟩

theorem vectors27 {m : Quad} (ho : Extended.Orders 27 m) (h : Cuts27 m)
    (h₁ : 33*m.a + 77*m.b + 91*m.c + 58*m.d ≤ 76*27)
    (h₂ : 55*m.a + 116*m.b + 110*m.c + 101*m.d ≤ 116*27) : Vectors27 m := by
  obtain ⟨a,b,c,d⟩ := m
  simp only [Extended.Orders, Quad.LE, Cuts27, Vectors27, Quad.mk.injEq] at *
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := h
  rcases ho with h'|h'|h'|h'|h'|h'|h'|h'|h'
  · exact (h0 (by omega) (by omega)).elim
  · by_cases ha6 : a ≤ 6
    · exact (h1 (by omega) (by omega)).elim
    · by_cases ha7 : a ≤ 7
      · refine Or.inl ?_
        omega
      · refine Or.inr (Or.inl ?_)
        omega
  · by_cases ha7 : a ≤ 7
    · by_cases hb8 : b ≤ 8
      · by_cases hc7 : c ≤ 7
        · by_cases hd8 : d ≤ 8
          · refine Or.inr (Or.inr (Or.inl ?_))
            omega
          · refine Or.inl ?_
            omega
        · refine Or.inr (Or.inr (Or.inr (Or.inl ?_)))
          omega
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))
        omega
    · by_cases ha8 : a ≤ 8
      · by_cases hd8 : d ≤ 8
        · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))
          omega
        · refine Or.inr (Or.inl ?_)
          omega
      · by_cases ha9 : a ≤ 9
        · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))))
          omega
        · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))))
          omega
  · by_cases ha7 : a ≤ 7
    · by_cases hd7 : d ≤ 7
      · exact (h2 (by omega) (by omega)).elim
      · refine Or.inr (Or.inr (Or.inr (Or.inl ?_)))
        omega
    · by_cases ha8 : a ≤ 8
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))))))
        omega
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))))))
        omega
  · by_cases ha7 : a ≤ 7
    · by_cases hd8 : d ≤ 8
      · by_cases hb9 : b ≤ 9
        · by_cases hc6 : c ≤ 6
          · exact (h3 (by omega) (by omega)).elim
          · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))
            omega
        · exact (h3 (by omega) (by omega)).elim
      · by_cases hd9 : d ≤ 9
        · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))))))))
          omega
        · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))))))))
          omega
    · by_cases ha8 : a ≤ 8
      · by_cases hb9 : b ≤ 9
        · by_cases hd8 : d ≤ 8
          · exact (h3 (by omega) (by omega)).elim
          · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))))))))))
            omega
        · exact (h3 (by omega) (by omega)).elim
      · exact (h3 (by omega) (by omega)).elim
  · by_cases ha8 : a ≤ 8
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))))))))))
      omega
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))))))))))))
      omega
  · by_cases ha9 : a ≤ 9
    · by_cases hb5 : b ≤ 5
      · exact (h4 (by omega) (by omega)).elim
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (?_)))))))))))))))
        omega
    · exact (h4 (by omega) (by omega)).elim
  · by_cases ha9 : a ≤ 9
    · by_cases hb7 : b ≤ 7
      · exact (h5 (by omega) (by omega)).elim
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))))))
        omega
    · exact (h5 (by omega) (by omega)).elim
  · exact (h6 (by omega) (by omega) (by omega)).elim

end Erdos699.Peaks.Eight.Quint.Geo.High.Coupled
