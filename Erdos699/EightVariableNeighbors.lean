module

public import Erdos699.EightVariableCandidate
import all Erdos699.EightHighTotal5102

/-! # Four further pairs of forbidden occupied row orders -/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Geo.High.Coupled
open Finset MvPolynomial Slots Nine Solo ShortSpan Residual Quartic025 Conic025 ExtendedContact
set_option Elab.async false
set_option maxHeartbeats 2300000
set_option exponentiation.threshold 2000000000

open Nine.Combine ProductTree PeakBoundary

variable {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩)
include hij hj hbad hr

private theorem table : ProductTree.Valid HighTotal.rows (levels n) := by
  choose pos ht hd using fun p => Slots.locate (by decide : 1 ≤ 8) n p
  have he : (Quad.pack pos).LE ⟨7,7,7,7⟩ :=
    ⟨Nat.le_of_lt_succ (ht 2), Nat.le_of_lt_succ (ht 3),
      Nat.le_of_lt_succ (ht 5), Nat.le_of_lt_succ (ht 7)⟩
  exact HighTotal.validRows (triple_large hij hj hbad (Or.inr (Or.inl hr)))
    (CyclicEight.high_height_large hij hj hbad (Or.inr (Or.inl hr)))
    (JointSlots.input hij hj hbad he (hd 2) (hd 3) (hd 5) (hd 7))

private theorem conflict (i : ℕ) (u : Quad)
    (hi : (fetch HighTotal.rows i).C ≤ (fetch HighTotal.rows i).value u) (hu : u.LE (levels n)) : False := by
  have hl : (fetch HighTotal.rows i).value u ≤ (fetch HighTotal.rows i).value (levels n) := by
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (min_le_min (Nat.mul_le_mul_left _ hu.1) le_rfl)
      (min_le_min (Nat.mul_le_mul_left _ hu.2.1) le_rfl))
      (min_le_min (Nat.mul_le_mul_left _ hu.2.2.1) le_rfl))
      (min_le_min (Nat.mul_le_mul_left _ hu.2.2.2) le_rfl)
  exact Nat.not_lt_of_ge (hi.trans hl) (valid_fetch (table hij hj hbad hr) i)

theorem pair24 {F : Biv} {μ : GridPt → ℕ} (c : Extended.Equation n j 4100 F μ)
    (hdeg : F.totalDegree = 24) (ha : (occupiedOrders μ).a ≤ 5)
    (hb : (occupiedOrders μ).b ≤ 7) : False := by
  have hp : Three.placement (residues n 3) := Or.inr (Or.inl hr)
  have hw := (slot_pack hij hj hbad).trans hr
  have za : 777305 ≤ (levels n).a :=
    lower hij hj hbad hp c (p:=2) (t:=5) (v:=619) (b:=250) (S:=5) (L:=777305)
      (by decide) (by decide) (congrArg Quad.a hw) ha (by rw [hdeg]; decide +kernel)
  have zb : 700501 ≤ (levels n).b :=
    lower hij hj hbad hp c (p:=3) (t:=1) (v:=854) (b:=368) (S:=7) (L:=700501)
      (by decide) (by decide) (congrArg Quad.b hw) hb (by rw [hdeg]; decide +kernel)
  exact conflict hij hj hbad hr 9 ⟨777305,700501,0,0⟩ (by decide +kernel)
    ⟨za,zb,Nat.zero_le _,Nat.zero_le _⟩

theorem pair25 {F : Biv} {μ : GridPt → ℕ} (c : Extended.Equation n j 4100 F μ)
    (hdeg : F.totalDegree = 25) (ha : (occupiedOrders μ).a ≤ 5)
    (hd : (occupiedOrders μ).d ≤ 8) : False := by
  have hp : Three.placement (residues n 3) := Or.inr (Or.inl hr)
  have hw := (slot_pack hij hj hbad).trans hr
  have za : 785715 ≤ (levels n).a :=
    lower hij hj hbad hp c (p:=2) (t:=5) (v:=634) (b:=248) (S:=5) (L:=785715)
      (by decide) (by decide) (congrArg Quad.a hw) ha (by rw [hdeg]; decide +kernel)
  have zd : 670337 ≤ (levels n).d :=
    lower hij hj hbad hp c (p:=7) (t:=2) (v:=797) (b:=375) (S:=8) (L:=670337)
      (by decide) (by decide) (congrArg Quad.d hw) hd (by rw [hdeg]; decide +kernel)
  exact conflict hij hj hbad hr 14 ⟨785715,0,0,670337⟩ (by decide +kernel)
    ⟨za,Nat.zero_le _,Nat.zero_le _,zd⟩

theorem pair26 {F : Biv} {μ : GridPt → ℕ} (c : Extended.Equation n j 4100 F μ)
    (hdeg : F.totalDegree = 26) (hc : (occupiedOrders μ).c ≤ 7)
    (hd : (occupiedOrders μ).d ≤ 7) : False := by
  have hp : Three.placement (residues n 3) := Or.inr (Or.inl hr)
  have hw := (slot_pack hij hj hbad).trans hr
  have zc : 725606 ≤ (levels n).c :=
    lower hij hj hbad hp c (p:=5) (t:=0) (v:=1242) (b:=453) (S:=7) (L:=725606)
      (by decide) (by decide) (congrArg Quad.c hw) hc (by rw [hdeg]; decide +kernel)
  have zd : 721043 ≤ (levels n).d :=
    lower hij hj hbad hp c (p:=7) (t:=2) (v:=813) (b:=339) (S:=7) (L:=721043)
      (by decide) (by decide) (congrArg Quad.d hw) hd (by rw [hdeg]; decide +kernel)
  exact conflict hij hj hbad hr 3 ⟨0,0,725606,721043⟩ (by decide +kernel)
    ⟨Nat.zero_le _,Nat.zero_le _,zc,zd⟩

theorem pair27 {F : Biv} {μ : GridPt → ℕ} (c : Extended.Equation n j 4100 F μ)
    (hdeg : F.totalDegree = 27) (hb : (occupiedOrders μ).b ≤ 8)
    (hc : (occupiedOrders μ).c ≤ 7) : False := by
  have hp : Three.placement (residues n 3) := Or.inr (Or.inl hr)
  have hw := (slot_pack hij hj hbad).trans hr
  have zb : 696016 ≤ (levels n).b :=
    lower hij hj hbad hp c (p:=3) (t:=1) (v:=996) (b:=415) (S:=8) (L:=696016)
      (by decide) (by decide) (congrArg Quad.b hw) hb (by rw [hdeg]; decide +kernel)
  have zc : 735545 ≤ (levels n).c :=
    lower hij hj hbad hp c (p:=5) (t:=0) (v:=1353) (b:=470) (S:=7) (L:=735545)
      (by decide) (by decide) (congrArg Quad.c hw) hc (by rw [hdeg]; decide +kernel)
  exact conflict hij hj hbad hr 17 ⟨0,696016,735545,0⟩ (by decide +kernel)
    ⟨Nat.zero_le _,zb,zc,Nat.zero_le _⟩

end Erdos699.Peaks.Eight.Quint.Geo.High.Coupled
