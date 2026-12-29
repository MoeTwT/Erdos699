module

public import Erdos699.EightHighFree
public import Erdos699.EightLongLimit
public import Erdos699.EightHighOrders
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
namespace Erdos699.Peaks.Eight.Quint.Geo.High
open Finset MvPolynomial Slots Nine Solo ShortSpan Residual Quartic025

set_option Elab.async false
set_option maxHeartbeats 1900000
set_option exponentiation.threshold 1000000000

/-- The row has r strong marks. Every remaining position costs at most 1997. -/
def Limit (d t S ℓ : ℕ) : Prop :=
  ∃ r ∈ range (t+1), ∀ K b e : ℕ, 21 ≤ K → K ≤ 2000 → d ≤ b → b ≤ 1000 →
    4125*((r+1)*(K*(K+1)/2)) + 24000000*(K*S) <
      24000000*((b+1)*(b+2)/2 - (b-d+1)*(b-d+2)/2) →
    70000+b*1000000 ≤ e*K → 1000000 ≤ ℓ+2+e+1997*(t-r)

variable {n j : ℕ} {F : Biv} {μ : GridPt → ℕ}
    (c : Equation n j 4100 F μ) (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
include c hij hj hbad

theorem occupied_limit (hr : Three.placement (residues n 3)) {p t : ℕ}
    (hp : p ∈ Erdos699.Peaks.indices 8) (hslot : slot n p = t) :
    Limit F.totalDegree t (sectionOrder (restrictOrder n j μ) t) (low 9 1000000 n p) := by
  have ht : t < 8 := hslot ▸ slot_lt n p
  have hr1 : 1 ≤ (rowPoints n j t).card := by
    rw [rowPoints_card]
    exact strong_one hij hj hbad hr ht
  have hr2 := rowPoints_le hij hj hbad ht
  refine ⟨(rowPoints n j t).card-1,mem_range.mpr (by omega),?_⟩
  intro K b e hk hk' hb hb' hg he
  rw [Nat.sub_add_cancel hr1] at hg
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
  have hu := section_product c hij hj hbad hr ht hk hk' hb hb'
    (by omega : 3*b ≤ 4100) hg he
  rw [rowPoints,prod_image (fun _ _ _ _ eq => (Prod.mk.inj eq).2)] at hu
  let g := fun s => Nat.gcd (n-t) (j-s)
  let W := (marks n j t).filter fun s => ¬n^1997 < (g s)^1000000
  have hc : (rowPoints n j t).card + W.card ≤ t+1 := by
    rw [rowPoints_card]
    have hs : marks n j t ⊆ range (t+1) := fun _ hm =>
      mem_range.mpr (Nat.lt_succ_of_le (mark_le hij hj hbad ht hm))
    apply le_trans _ ((card_le_card hs).trans (card_range _).le)
    exact (card_filter_add_card_filter_not (s:=marks n j t)
      (fun s => n^1997 < (g s)^1000000)).le
  have hweak : (∏ s ∈ W, g s)^1000000 ≤ n^(1997*W.card) := by
    rw [← prod_pow,pow_mul,← prod_const]
    apply prod_le_prod
    intro s hs
    exact le_of_not_gt (mem_filter.mp hs).2
  have hZ' : Z^1000000 ≤ n^(e+1997*W.card) := by
    have he' : Z = (∏ s ∈ strongMarks n j t, g s) * (∏ s ∈ W, g s) :=
      (prod_filter_mul_prod_filter_not (marks n j t) (fun s => n^1997 < (g s)^1000000) g).symm
    rw [he',mul_pow,pow_add]
    exact Nat.mul_le_mul hu.le hweak
  have hcap := singleton_cap (p:=p) (t:=W.card) (e:=e) (by decide : 0 < 2) (by decide)
    (large hij hj hbad) (by omega) (Z:=Z) (by
      rw [show 840 = 2*420 by decide, Nat.mul_assoc 2, Nat.mul_assoc 2]
      exact (show n ≤ 2*(n-t) by omega).trans (Nat.mul_le_mul_left _ hd)) hZ'
  omega

end Erdos699.Peaks.Eight.Quint.Geo.High
