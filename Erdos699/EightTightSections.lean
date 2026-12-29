module

public import Erdos699.EightTightPower
public import Erdos699.EightLongLimit
public import Erdos699.EightContactCases
import all Erdos699.EightMoreSingle

/-!
# The two borderline cases in degrees eleven and twelve

Only three individual sections need the increased coefficient budget.
The existing capped rows with indices 37 and 48 then suffice.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Geo
open Finset MvPolynomial Slots Nine Solo ShortSpan Residual Quartic025

set_option Elab.async false
set_option maxHeartbeats 1900000
set_option maxRecDepth 60000
set_option exponentiation.threshold 1000000000

def TightLimit (d t S ℓ : ℕ) : Prop :=
  ∀ K b e : ℕ, 16 ≤ K → K ≤ 2000 → d ≤ b → b ≤ 1000 →
    (4100+25)*((t+1)*(K*(K+1)/2)) + 40700000*(K*S) <
      40700000*((b+1)*(b+2)/2 - (b-d+1)*(b-d+2)/2) →
    90000+b*1000000 ≤ e*K → 1000000 ≤ ℓ+2+e

theorem Equation.enlarge {n j H : ℕ} {F : Biv} {μ : GridPt → ℕ}
    (h : Equation n j H F μ) : Equation n j 4100 F μ :=
  ⟨h.prime,h.lo,h.hi,by decide,le_rfl,
    fun i => (h.height i).trans (Nat.pow_le_pow_right (by decide)
      (Nat.sub_le_sub_right h.hhi _)),h.root,h.upper,h.lower⟩

variable {n j : ℕ} {F : Biv} {μ : GridPt → ℕ}
    (c : Equation n j 4100 F μ) (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
include c hij hj hbad

private theorem tight_product (hr : Three.placement (residues n 3))
    (hd : F.totalDegree ≤ 12) {t K b e : ℕ} (ht : t < 8) (hk : 16 ≤ K) (hk' : K ≤ 2000)
    (hb : F.totalDegree ≤ b) (hb' : b ≤ 1000)
    (hg : (4100+25)*((t+1)*(K*(K+1)/2)) + 40700000*(K*sectionOrder μ t) <
      40700000*((b+1)*(b+2)/2 - (b-F.totalDegree+1)*(b-F.totalDegree+2)/2))
    (he : 90000+b*1000000 ≤ e*K) :
    (∏ s ∈ range (t+1), Nat.gcd (n-t) (j-s))^1000000 < n^e := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : K ≠ 0)
  have hw := section_le c t
  have hpc := gridRow_size t
  have hs := section_sum μ t
  have ht' : (gridRow t).card ≤ 8 := by omega
  have hl := TightContact.product_bound (P:=gridRow t) (k:=k) (b:=b) (μ:=μ)
    (PeakBoundary.triple_large hij hj hbad hr) hij hj ((by decide : 100 ≤ 600).trans c.hlo)
    c.hhi (by omega) c.prime hd c.height c.root (by
      rintro p hp
      obtain ⟨s,hs',rfl⟩ := mem_image.mp hp
      exact ⟨ht,(Nat.le_of_lt_succ (mem_range.mp hs')).trans_lt ht⟩)
    (fun p _ => c.upper p) hb hb' (fun p hp =>
      (single_le_sum (f:=μ) (fun _ _ => Nat.zero_le _) hp).trans
        (hs.le.trans (hw.trans (c.hi.trans (by omega))))) (by
      have h1 := Nat.mul_le_mul hk' (Nat.succ_le_succ hk')
      exact (Nat.mul_le_mul ht' (Nat.div_le_div_right h1)).trans (by decide))
    (by rw [hpc,hs]; exact hg)
    ((Nat.mul_le_mul hk' (Nat.mul_le_mul ht' ht')).trans (by decide)) he
  rw [gridRow,prod_image (fun _ _ _ _ eq => (Prod.mk.inj eq).2)] at hl
  exact hl

private theorem tight_limit (hd₀ : F.totalDegree ≤ 12)
    (hr : Three.placement (residues n 3)) {p t : ℕ}
    (hp : p ∈ Erdos699.Peaks.indices 8) (hslot : slot n p = t) :
    TightLimit F.totalDegree t (sectionOrder μ t) (low 9 1000000 n p) := by
  intro K b e hk hk' hb hb' hg he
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
  have hu := tight_product c hij hj hbad hr hd₀ ht hk hk' hb hb' hg he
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


variable (h : residues n 3 = ⟨5,1,0,2⟩)
include h

theorem degree_ne_eleven : F.totalDegree ≠ 11 := by
  intro hd
  have hr : Three.placement (residues n 3) := Or.inr (Or.inl h)
  have hw := (slot_pack hij hj hbad).trans h
  have hs := limits5102 c hij hj hbad h
  have ha := tight_limit c hij hj hbad (by omega) hr (p:=2) (t:=5)
    (by decide) (congrArg Quad.a hw)
  have hc := tight_limit c hij hj hbad (by omega) hr (p:=5) (t:=0)
    (by decide) (congrArg Quad.c hw)
  rw [hd] at hs ha hc
  have hm := hs.degree11
  have h5 : sectionOrder μ 5 = 3 := congrArg Quad.a hm
  have h0 : sectionOrder μ 0 = 2 := congrArg Quad.c hm
  rw [h5] at ha
  rw [h0] at hc
  have hA : 705954 ≤ (levels n).a := by
    have hu := ha 371 109 294044 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)
    change 705954 ≤ low 9 1000000 n 2
    clear * - hu
    omega
  have hC : 809478 ≤ (levels n).c := by
    have hu := hc 982 187 190520 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)
    change 809478 ≤ low 9 1000000 n 5
    clear * - hu
    omega
  exact hs.exclude 37 ⟨705954,0,809478,0⟩ (by decide +kernel)
    ⟨hA,Nat.zero_le _,hC,Nat.zero_le _⟩

theorem degree_twelve_orders (hd : F.totalDegree = 12) :
    occupiedOrders μ = ⟨3,4,3,4⟩ := by
  have hr : Three.placement (residues n 3) := Or.inr (Or.inl h)
  have hw := (slot_pack hij hj hbad).trans h
  have hs := limits5102 c hij hj hbad h
  have ht := tight_limit c hij hj hbad (by omega) hr (p:=7) (t:=2)
    (by decide) (congrArg Quad.d hw)
  rw [hd] at hs ht
  rcases hs.degree12 with hm|hm
  · exact hm
  have h2 : sectionOrder μ 2 = 3 := congrArg Quad.d hm
  rw [h2] at ht
  have hD : 734711 ≤ (levels n).d := by
    have hu := ht 611 162 265287 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)
    change 734711 ≤ low 9 1000000 n 7
    clear * - hu
    omega
  have h0 : (occupiedOrders μ).c ≤ 4 := (show (occupiedOrders μ).c = 4 from congrArg Quad.c hm).le
  have hC : 656736 ≤ (levels n).c := hs.cc.lower (M:=4) 880 302 343262
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h0
  exact (hs.exclude 48 ⟨0,0,656736,734711⟩ (by decide +kernel)
    ⟨Nat.zero_le _,Nat.zero_le _,hC,hD⟩).elim

theorem orders_through_thirteen (hd : F.totalDegree ≤ 13) :
    F.totalDegree = 12 ∧ occupiedOrders μ = ⟨3,4,3,4⟩ := by
  have hs := limits5102 c hij hj hbad h
  have hlo := c.lo
  have hne := degree_ne_eleven c hij hj hbad h
  have hcases : F.totalDegree = 9 ∨ F.totalDegree = 10 ∨
      F.totalDegree = 12 ∨ F.totalDegree = 13 := by omega
  rcases hcases with he|he|he|he
  · rw [he] at hs
    exact hs.degree9.elim
  · rw [he] at hs
    exact hs.degree10.elim
  · exact ⟨he,degree_twelve_orders c hij hj hbad h he⟩
  · rw [he] at hs
    exact hs.degree13.elim

end Erdos699.Peaks.Eight.Quint.Geo
