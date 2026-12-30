module

public import Erdos699.EightVariableTogether
public import Erdos699.EightVariableData

/-! # An exclusion for degree twenty-five using three simultaneous estimates -/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Geo.High.Coupled
open Finset MvPolynomial Slots Nine Solo ShortSpan Residual Quartic025 Conic025 ExtendedContact
open PeakBoundary Hk.Neighbors
set_option Elab.async false
set_option maxHeartbeats 2800000
set_option exponentiation.threshold 2000000000

variable {n j : ℕ} {F : Biv} {μ : GridPt → ℕ}
    (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩) (c : Extended.Equation n j 4100 F μ)
include hij hj hbad hr c

theorem no7958 (hd : F.totalDegree = 25) (hm : occupiedOrders μ = ⟨7,9,5,8⟩) : False := by
  have hp : Three.placement (residues n 3) := Or.inr (Or.inl hr)
  have h := raw_data hij hj hbad hr c
  have hw := (slot_pack hij hj hbad).trans hr
  have hc : 794507 ≤ (levels n).c :=
    lower hij hj hbad hp c (p:=5) (t:=0) (v:=1323) (b:=384) (S:=5) (L:=794507)
      (by decide) (by decide) (congrArg Quad.c hw) (congrArg Quad.c hm).le (by rw [hd]; decide +kernel)
  have he : 670337 ≤ (levels n).d :=
    lower hij hj hbad hp c (p:=7) (t:=2) (v:=797) (b:=375) (S:=8) (L:=670337)
      (by decide) (by decide) (congrArg Quad.d hw) (congrArg Quad.d hm).le (by rw [hd]; decide +kernel)
  have ub : (levels n).b < 646567 := by
    by_contra! hn
    exact h.exclude 634 ⟨0,646567,794507,0⟩ (by decide +kernel)
      ⟨Nat.zero_le _,hn,hc,Nat.zero_le _⟩
  have ud : (levels n).d < 674001 := by
    by_contra! hn
    exact h.exclude 28 ⟨0,0,794507,674001⟩ (by decide +kernel)
      ⟨Nat.zero_le _,Nat.zero_le _,hc,hn⟩
  have uc : (levels n).c < 804073 := by
    by_contra! hn
    exact h.exclude 50 ⟨0,0,804073,670337⟩ (by decide +kernel)
      ⟨Nat.zero_le _,Nat.zero_le _,hn,he⟩
  have ub' (hh : 797369 ≤ (levels n).c) : (levels n).b < 638769 := by
    by_contra! hn
    exact h.exclude 43 ⟨0,638769,797369,0⟩ (by decide +kernel)
      ⟨Nat.zero_le _,hn,hh,Nat.zero_le _⟩
  have ht : (Combine.Row.mk ⟨1,0,1,0⟩ ⟨717423,0,799586,0⟩ 1511238).holds (levels n) :=
    ProductTree.valid_fetch h.hv 39
  simp only [Combine.Row.holds, Combine.Row.value, one_mul, zero_mul, min_self, add_zero] at ht
  have hle : (occupiedOrders μ).LE ⟨7,9,5,8⟩ := by
    rw [hm]
    exact ⟨le_rfl,le_rfl,le_rfl,le_rfl⟩
  by_cases hu : 799586 ≤ (levels n).c
  · have z := Together.lower hij hj hbad hr c (v:=⟨352,184,27,484⟩) (b:=444) hle
      (by rw [hd]; decide +kernel)
    have hb := ub' ((by decide : 797369 ≤ 799586).trans hu)
    clear * - z hu hb uc ud ht
    simp only [Together.charge] at z
    omega
  have hac : (levels n).a + (levels n).c ≤ 1511237 := by
    clear * - ht hu hc
    omega
  by_cases hl : 797369 ≤ (levels n).c
  · have z := Together.lower hij hj hbad hr c (v:=⟨292,27,292,471⟩) (b:=419) hle
      (by rw [hd]; decide +kernel)
    have hb := ub' hl
    clear * - z hac hb ud
    simp only [Together.charge] at z
    omega
  · have z := Together.lower hij hj hbad hr c (v:=⟨254,27,637,484⟩) (b:=482) hle
      (by rw [hd]; decide +kernel)
    clear * - z hac ub ud hl
    simp only [Together.charge] at z
    omega

end Erdos699.Peaks.Eight.Quint.Geo.High.Coupled
