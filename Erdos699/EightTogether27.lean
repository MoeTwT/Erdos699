module

public import Erdos699.EightVariableTogether
public import Erdos699.EightVariableData
public import Erdos699.EightHighTotal5102

/-! # Two short exclusions for degree twenty-seven -/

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

theorem no7969 (hd : F.totalDegree = 27) (hm : occupiedOrders μ = ⟨7,9,6,9⟩) : False := by
  have hp : Three.placement (residues n 3) := Or.inr (Or.inl hr)
  have h := raw_data hij hj hbad hr c
  have hw := (slot_pack hij hj hbad).trans hr
  have ha : 726724 ≤ (levels n).a :=
    lower hij hj hbad hp c (p:=2) (t:=5) (v:=625) (b:=283) (S:=7) (L:=726724)
      (by decide) (by decide) (congrArg Quad.a hw) (congrArg Quad.a hm).le (by rw [hd]; decide +kernel)
  have hc : 772421 ≤ (levels n).c :=
    lower hij hj hbad hp c (p:=5) (t:=0) (v:=1423) (b:=436) (S:=6) (L:=772421)
      (by decide) (by decide) (congrArg Quad.c hw) (congrArg Quad.c hm).le (by rw [hd]; decide +kernel)
  have ua : (levels n).a < 727357 := by
    by_contra! hn
    exact h.exclude 38 ⟨727357,0,772421,0⟩ (by decide +kernel)
      ⟨hn,Nat.zero_le _,hc,Nat.zero_le _⟩
  have uc : (levels n).c < 773054 := by
    by_contra! hn
    exact h.exclude 38 ⟨726724,0,773054,0⟩ (by decide +kernel)
      ⟨ha,Nat.zero_le _,hn,Nat.zero_le _⟩
  have z := Together.lower hij hj hbad hr c (m:=⟨7,9,6,9⟩) (v:=⟨548,27,1214,27⟩) (b:=552)
    (by rw [hm]; exact ⟨le_rfl,le_rfl,le_rfl,le_rfl⟩) (by rw [hd]; decide +kernel)
  have hu := (high_total5102 hij hj hbad hr).1
  clear * - z hu ua uc
  simp only [Together.charge,Quad.sum] at z hu
  omega

theorem no8887 (hd : F.totalDegree = 27) (hm : occupiedOrders μ = ⟨8,8,8,7⟩) : False := by
  have hp : Three.placement (residues n 3) := Or.inr (Or.inl hr)
  have hw := (slot_pack hij hj hbad).trans hr
  have hc : 698702 ≤ (levels n).c :=
    lower hij hj hbad hp c (p:=5) (t:=0) (v:=1287) (b:=500) (S:=8) (L:=698702)
      (by decide) (by decide) (congrArg Quad.c hw) (congrArg Quad.c hm).le (by rw [hd]; decide +kernel)
  have he : 731007 ≤ (levels n).d :=
    lower hij hj hbad hp c (p:=7) (t:=2) (v:=832) (b:=336) (S:=7) (L:=731007)
      (by decide) (by decide) (congrArg Quad.d hw) (congrArg Quad.d hm).le (by rw [hd]; decide +kernel)
  have ht := slot_lt n
  have hq := slot_dvd n
  have hs : (Quad.pack (slot n)).LE ⟨7,7,7,7⟩ :=
    ⟨Nat.le_of_lt_succ (ht 2), Nat.le_of_lt_succ (ht 3),
      Nat.le_of_lt_succ (ht 5), Nat.le_of_lt_succ (ht 7)⟩
  have hin := JointSlots.input hij hj hbad hs (hq 2) (hq 3) (hq 5) (hq 7)
  have hn := triple_large hij hj hbad hp
  exact (third_corner57 (c:=698702) (d:=731007) hn hin (by decide +kernel)).elim
    (Nat.not_lt_of_ge he) (Nat.not_lt_of_ge hc)

end Erdos699.Peaks.Eight.Quint.Geo.High.Coupled
