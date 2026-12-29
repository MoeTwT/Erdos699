module

public import Erdos699.EightLongSection
public import Erdos699.EightGeoSignedPairs
public import Erdos699.EightContactData
public import Erdos699.Eight025Interpolation
public import Erdos699.EightMoreSingle
import all Erdos699.EightMoreSingle

/-!
# Necessary conditions on section orders for placement 5102

The same prime curve bounds the gcd products on the occupied rows
and meets the two explicit interpolation polynomials on the entire grid.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Geo
open Finset MvPolynomial Slots Nine Solo ShortSpan Residual Quartic025

set_option Elab.async false
set_option maxHeartbeats 1900000
set_option exponentiation.threshold 1000000000

variable {n j H : ℕ} {F : Biv} {μ : GridPt → ℕ}
    (c : Equation n j H F μ) (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
include c hij hj hbad

theorem occupied_limit (hr : Three.placement (residues n 3)) {p t : ℕ}
    (hp : p ∈ Erdos699.Peaks.indices 8) (hslot : slot n p = t) :
    ContactLimit F.totalDegree t (sectionOrder μ t) (low 9 1000000 n p) H := by
  intro K b e hk hk' hb hb' hh hg he
  have ht : t < 8 := hslot ▸ slot_lt n p
  have hw : Three.placement (Quad.pack (slot n)) := by rw [slot_pack hij hj hbad]; exact hr
  have hpeak (q : ℕ) (hq : q ∈ Erdos699.Peaks.indices 8) (he : slot n q = t) :
      top n 8 q ∣ top n 9 p := by
    obtain rfl := Quartic025.distinct hw hp hq (hslot.trans he.symm)
    apply pow_dvd_pow
    exact Finset.sup_le fun s hs => le_sup (f:=fun r => (n-r).factorization p)
      (range_mono (by decide : 8 ≤ 9) hs)
  let Z := ∏ u ∈ marks n j t, Nat.gcd (n-t) (j-u)
  have hZ : 0 < Z := prod_pos fun _ _ => Nat.gcd_pos_of_pos_left _ (by omega)
  have hP : 0 < top n 9 p := pow_pos (mem_filter.mp hp).2.pos _
  have hd : n-t ≤ 420 * top n 9 p * Z :=
    Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos (by decide) hP) hZ)
      (marks_product_dvd hij hj hbad ht hpeak)
  have hu := section_product c hij hj hbad hr ht hk hk' hb hb' hh hg he
  have hsub : marks n j t ⊆ range (t+1) :=
    fun _ hs => mem_range.mpr (Nat.lt_succ_of_le (mark_le hij hj hbad ht hs))
  have hle : Z ≤ ∏ s ∈ range (t+1), Nat.gcd (n-t) (j-s) :=
    prod_le_prod_of_subset_of_one_le hsub (fun _ _ _ => Nat.gcd_pos_of_pos_left _ (by omega))
  have hcap := singleton_cap (p:=p) (t:=0) (e:=e) (by decide : 0 < 2) (by decide)
    (large hij hj hbad) (by omega) (Z:=Z) (by
      rw [show 840 = 2*420 by decide, Nat.mul_assoc 2, Nat.mul_assoc 2]
      exact (show n ≤ 2*(n-t) by omega).trans (Nat.mul_le_mul_left _ hd))
    ((Nat.pow_le_pow_left hle _).trans hu.le)
  simpa using hcap

def occupiedOrders (μ : GridPt → ℕ) : Quad :=
  ⟨sectionOrder μ 5,sectionOrder μ 1,sectionOrder μ 0,sectionOrder μ 2⟩

theorem limits5102 (h : residues n 3 = ⟨5,1,0,2⟩) :
    ContactData F.totalDegree H (levels n) (occupiedOrders μ) := by
  have hr : Three.placement (residues n 3) := Or.inr (Or.inl h)
  have hw := (slot_pack hij hj hbad).trans h
  have ht := slot_lt n
  have hd := slot_dvd n
  have hs : (Quad.pack (slot n)).LE ⟨7,7,7,7⟩ :=
    ⟨Nat.le_of_lt_succ (ht 2), Nat.le_of_lt_succ (ht 3),
      Nat.le_of_lt_succ (ht 5), Nat.le_of_lt_succ (ht 7)⟩
  have hin := JointSlots.input hij hj hbad hs (hd 2) (hd 3) (hd 5) (hd 7)
  have hf := free_rows c hij hj hbad hr
  have hpos := (by decide : 0 < 9).trans_le c.lo
  exact contactData hin (PeakBoundary.triple_large hij hj hbad hr)
    (Ord5102.main_exact hij hj hbad ht hd hw)
    (Ord5102.trim_exact hij hj hbad ht hd hw)
    (occupied_limit c hij hj hbad hr (p:=2) (t:=5) (by decide) (congrArg Quad.a hw))
    (occupied_limit c hij hj hbad hr (p:=3) (t:=1) (by decide) (congrArg Quad.b hw))
    (occupied_limit c hij hj hbad hr (p:=5) (t:=0) (by decide) (congrArg Quad.c hw))
    (occupied_limit c hij hj hbad hr (p:=7) (t:=2) (by decide) (congrArg Quad.d hw))
    (cut87 c.prime hpos c.root c.lower hf (signed87_full hij hj (large hij hj hbad)))
    (cut118 c.prime hpos c.root c.lower hf (signed118_full hij hj))

end Erdos699.Peaks.Eight.Quint.Geo
