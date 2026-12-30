module

public import Erdos699.EightVariableNeighbors

/-! # Simultaneous bounds for two occupied row orders -/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Geo.High.Coupled
open Finset MvPolynomial Slots Nine Solo ShortSpan Residual Quartic025 Conic025 ExtendedContact
set_option Elab.async false
set_option maxHeartbeats 2300000
set_option exponentiation.threshold 2000000000

open PeakBoundary Hk Hk.Next25

variable {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩)
include hij hj hbad hr

theorem sides25 {F : Biv} {μ : GridPt → ℕ} (c : Extended.Equation n j 4100 F μ)
    (hd : F.totalDegree = 25) (ha : (occupiedOrders μ).a ≤ 6)
    (hc : (occupiedOrders μ).c ≤ 6) :
    (levels n).a < 747000 ∧ (levels n).c < 756742 := by
  have hp : Three.placement (residues n 3) := Or.inr (Or.inl hr)
  have hw := (slot_pack hij hj hbad).trans hr
  have za : 745818 ≤ (levels n).a :=
    lower hij hj hbad hp c (p:=2) (t:=5) (v:=554) (b:=253) (S:=6) (L:=745818)
      (by decide) (by decide) (congrArg Quad.a hw) ha (by rw [hd]; decide +kernel)
  have zc : 754663 ≤ (levels n).c :=
    lower hij hj hbad hp c (p:=5) (t:=0) (v:=1324) (b:=437) (S:=6) (L:=754663)
      (by decide) (by decide) (congrArg Quad.c hw) hc (by rw [hd]; decide +kernel)
  choose pos ht hdiv using fun p => Slots.locate (by decide : 1 ≤ 8) n p
  have he : (Quad.pack pos).LE ⟨7,7,7,7⟩ :=
    ⟨Nat.le_of_lt_succ (ht 2), Nat.le_of_lt_succ (ht 3),
      Nat.le_of_lt_succ (ht 5), Nat.le_of_lt_succ (ht 7)⟩
  have h := (Rounded.prices_of_ranks Rounded.ranks0413
    (JointSlots.input hij hj hbad he (hdiv 2) (hdiv 3) (hdiv 5) (hdiv 7))).h4
  constructor
  · by_contra! h₁
    exact (not_lt_of_ge (h.trans (price25_anti (by decide) h₁ zc))) (by decide +kernel)
  · by_contra! h₂
    exact (not_lt_of_ge (h.trans (price25_anti (by decide) za h₂))) (by decide +kernel)

end Erdos699.Peaks.Eight.Quint.Geo.High.Coupled
