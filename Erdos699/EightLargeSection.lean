module

public import Erdos699.EightLargePower
public import Erdos699.EightLargeData
public import Erdos699.EightLongLimit
public import Erdos699.EightHighOrders
public import Erdos699.EightGeoSignedPairs
public import Erdos699.EightContactData
public import Erdos699.Eight025Interpolation
public import Erdos699.EightMoreSingle
import all Erdos699.EightMoreSingle

/-! # Contact estimates at the larger row height -/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Geo.High
open Finset MvPolynomial Slots Nine Solo ShortSpan Residual Quartic025

set_option Elab.async false
set_option maxHeartbeats 1900000
set_option exponentiation.threshold 2000000000

section
variable {n j H : ℕ} {F : Biv} {μ : GridPt → ℕ}

variable (c : Equation n j H F μ)
include c

variable (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hn : 2^1100000000 ≤ n)
include hij hj hbad hn

theorem large_section_product {t K b e : ℕ} (ht : t < 8) (hk : 21 ≤ K) (hk' : K ≤ 2000)
    (hb : F.totalDegree ≤ b) (hb' : b ≤ 1000) (hh : 3*b ≤ H)
    (hg : (H+25)*((rowPoints n j t).card*(K*(K+1)/2)) + 54000000*(K*sectionOrder (restrictOrder n j μ) t) <
      54000000*((b+1)*(b+2)/2 - (b-F.totalDegree+1)*(b-F.totalDegree+2)/2))
    (he : 70000+b*1000000 ≤ e*K) :
    (∏ p ∈ rowPoints n j t, Nat.gcd (n-p.1) (j-p.2))^1000000 < n^e := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by clear hn; omega : K ≠ 0)
  have hw := section_le c t
  have hs := masked (μ:=μ) ht hij hj hbad
  have ht' := (rowPoints_le hij hj hbad ht).trans (show t+1 ≤ 8 by clear hn; omega)
  exact LargeContact.product_bound (P:=rowPoints n j t) (k:=k) (b:=b) (μ:=μ)
    hn hij hj ((by decide : 100 ≤ 3000).trans c.hlo)
    c.hhi hh c.prime c.hi c.height c.root
    (fun p hp => point_bounds hij hj hbad p (rowPoints_subset ht hp))
    (fun p _ => c.upper p) hb hb' (fun p hp =>
      (single_le_sum (f:=μ) (fun _ _ => Nat.zero_le _) hp).trans
        (hs.ge.trans (hw.trans (c.hi.trans (by clear hn; omega))))) (by
      have h1 := Nat.mul_le_mul hk' (Nat.succ_le_succ hk')
      exact (Nat.mul_le_mul ht' (Nat.div_le_div_right h1)).trans (by decide))
    (by rw [← hs]; exact hg)
    ((Nat.mul_le_mul hk' (Nat.mul_le_mul ht' ht')).trans (by decide)) he

end

variable {n j : ℕ} {F : Biv} {μ : GridPt → ℕ}
    (c : Equation n j 4100 F μ) (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
variable (hn : 2^1100000000 ≤ n)
include c hij hj hbad hn

theorem large_occupied_limit (hr : Three.placement (residues n 3)) {p t : ℕ}
    (hp : p ∈ Erdos699.Peaks.indices 8) (hslot : slot n p = t) :
    LargeLimit F.totalDegree t (sectionOrder (restrictOrder n j μ) t) (low 9 1000000 n p) := by
  have ht : t < 8 := hslot ▸ slot_lt n p
  have hr1 : 1 ≤ (rowPoints n j t).card := by
    rw [rowPoints_card]
    exact strong_one hij hj hbad hr ht
  have hr2 := rowPoints_le hij hj hbad ht
  refine ⟨(rowPoints n j t).card-1,mem_range.mpr (by clear hn; omega),?_⟩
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
  have hZ : 0 < Z := prod_pos fun _ _ => Nat.gcd_pos_of_pos_left _ (by clear hn; omega)
  have hP : 0 < top n 9 p := pow_pos (mem_filter.mp hp).2.pos _
  have hd : n-t ≤ 420 * top n 9 p * Z :=
    Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos (by decide) hP) hZ)
      (marks_product_dvd hij hj hbad ht hpeak)
  have hu := large_section_product c hij hj hbad hn ht hk hk' hb hb'
    (by clear hn; omega : 3*b ≤ 4100) hg he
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
    (large hij hj hbad) (by clear hn; omega) (Z:=Z) (by
      rw [show 840 = 2*420 by decide, Nat.mul_assoc 2, Nat.mul_assoc 2]
      exact (show n ≤ 2*(n-t) by clear hn; omega).trans (Nat.mul_le_mul_left _ hd)) hZ'
  clear hn
  omega

theorem large_limits5102 (h : residues n 3 = ⟨5,1,0,2⟩) :
    LargeData F.totalDegree (levels n) (occupiedOrders (restrictOrder n j μ)) := by
  have hr : Three.placement (residues n 3) := Or.inr (Or.inl h)
  have hw := (slot_pack hij hj hbad).trans h
  exact ⟨limits5102 c hij hj hbad h,
    large_occupied_limit c hij hj hbad hn hr (p:=2) (t:=5) (by decide) (congrArg Quad.a hw),
    large_occupied_limit c hij hj hbad hn hr (p:=3) (t:=1) (by decide) (congrArg Quad.b hw),
    large_occupied_limit c hij hj hbad hn hr (p:=5) (t:=0) (by decide) (congrArg Quad.c hw),
    large_occupied_limit c hij hj hbad hn hr (p:=7) (t:=2) (by decide) (congrArg Quad.d hw)⟩

end Erdos699.Peaks.Eight.Quint.Geo.High
