module

public import Erdos699.EightLongPower
public import Erdos699.EightContactRows
public import Erdos699.EightMorePoints
public import Erdos699.EightWideLine
public import Erdos699.EightPeakBoundary
import all Erdos699.EightFiveSection

/-!
# Contact along an entire triangular row

All positions are used, including positions of order zero. In particular
there is no loss for discarding small gcds on occupied rows.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Geo
open Finset MvPolynomial ShortSpan

set_option Elab.async false
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 1000000000

structure Equation (n j H : ℕ) (F : Biv) (μ : GridPt → ℕ) : Prop where
  prime : Prime F
  lo : 9 ≤ F.totalDegree
  hi : F.totalDegree ≤ 15
  hlo : 600 ≤ H
  hhi : H ≤ 4100
  height : ∀ e, (F.coeff e).natAbs ≤ 2^(H-100)
  root : eval ![(n:ℤ),(j:ℤ)] F = 0
  upper : ∀ p, ∃ d ∈ (shiftAt (center p) F).support, d 0 + d 1 ≤ μ p
  lower : ∀ p, ∀ d : Exp2, d 0 + d 1 < μ p → (shiftAt (center p) F).coeff d = 0

variable {n j H : ℕ} {F : Biv} {μ : GridPt → ℕ}

theorem equation_of_prime (hf : Prime F) (hd : 9 ≤ F.totalDegree) (hi : F.totalDegree ≤ 15)
    (hl : 600 ≤ H) (hh : H ≤ 4100) (hb : ∀ e, (F.coeff e).natAbs ≤ 2^(H-100))
    (hz : eval ![(n:ℤ),(j:ℤ)] F = 0) : ∃ μ, Equation n j H F μ := by
  choose μ hu hv using fun p : GridPt => local_order hf.ne_zero (center p)
  exact ⟨μ,hf,hd,hi,hl,hh,hb,hz,hu,hv⟩

def gridRow (t : ℕ) : Finset GridPt :=
  (range (t+1)).image fun s => (t,s)

theorem gridRow_size (t : ℕ) : (gridRow t).card = t+1 := by
  rw [gridRow,card_image_of_injective _ (fun _ _ he => (Prod.mk.inj he).2),card_range]

theorem section_sum (μ : GridPt → ℕ) (t : ℕ) :
    ∑ p ∈ gridRow t, μ p = sectionOrder μ t := by
  rw [gridRow,sum_image (fun _ _ _ _ he => (Prod.mk.inj he).2)]
  rfl

variable (c : Equation n j H F μ)
include c

theorem section_le (t : ℕ) : sectionOrder μ t ≤ F.totalDegree :=
  Wide.vertical_order_le c.prime rfl ((by decide : 2 ≤ 9).trans c.lo) t
    (range (t+1)) (fun s => μ (t,s)) (fun s _ => c.lower (t,s))

variable (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3))
include hij hj hbad hr

theorem section_product {t K b e : ℕ} (ht : t < 8) (hk : 16 ≤ K) (hk' : K ≤ 2000)
    (hb : F.totalDegree ≤ b) (hb' : b ≤ 1000) (hh : 3*b ≤ H)
    (hg : (H+25)*((t+1)*(K*(K+1)/2)) + 32000000*(K*sectionOrder μ t) <
      32000000*((b+1)*(b+2)/2 - (b-F.totalDegree+1)*(b-F.totalDegree+2)/2))
    (he : 70000+b*1000000 ≤ e*K) :
    (∏ s ∈ range (t+1), Nat.gcd (n-t) (j-s))^1000000 < n^e := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : K ≠ 0)
  have hw := section_le c t
  have hpc := gridRow_size t
  have hs := section_sum μ t
  have ht' : (gridRow t).card ≤ 8 := by omega
  have hl := LongContact.product_bound (P:=gridRow t) (k:=k) (b:=b) (μ:=μ)
    (PeakBoundary.triple_large hij hj hbad hr) hij hj ((by decide : 100 ≤ 600).trans c.hlo)
    c.hhi hh c.prime c.hi c.height c.root (by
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

omit c hij hj hbad hr in
private theorem free_gap {d : ℕ} (lo : 9 ≤ d) (hi : d ≤ 15) :
    (4100+25)*(8*(180*(180+1)/2)) + 32000000*(180*(d-1)) <
      32000000*((176+1)*(176+2)/2 - (176-d+1)*(176-d+2)/2) := by
  have h : d = 9 ∨ d = 10 ∨ d = 11 ∨ d = 12 ∨ d = 13 ∨ d = 14 ∨ d = 15 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem free_rows : FullRows (sectionOrder μ) F.totalDegree := by
  intro t ht
  have ht' : t < 8 := by simp at ht; omega
  refine (section_le c t).eq_of_not_lt ?_
  intro h
  have he := section_product c hij hj hbad hr (K:=180) (b:=176) (e:=984023) ht'
    (by decide) (by decide) (c.hi.trans (by decide)) (by decide)
    ((by decide : 3*176 ≤ 600).trans c.hlo) (by
      apply lt_of_le_of_lt _ (free_gap c.lo c.hi)
      exact Nat.add_le_add (Nat.mul_le_mul (Nat.add_le_add_right c.hhi _)
        (Nat.mul_le_mul_right _ ht')) (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))))
    (by decide)
  have hw := rowPoints_weight hij hj hbad hr ht
  rw [rowPoints,prod_image (fun _ _ _ _ eq => (Prod.mk.inj eq).2)] at hw
  have hsub : Solo.strongMarks n j t ⊆ range (t+1) :=
    fun s hs => mem_range.mpr (Nat.lt_succ_of_le (Quartic025.mark_le hij hj hbad ht' (mem_filter.mp hs).1))
  have hl : (∏ s ∈ Solo.strongMarks n j t, Nat.gcd (n-t) (j-s)) ≤
      ∏ s ∈ range (t+1), Nat.gcd (n-t) (j-s) :=
    prod_le_prod_of_subset_of_one_le hsub (fun s _ _ => Nat.gcd_pos_of_pos_left _ (by omega))
  exact he.not_ge ((Nat.pow_le_pow_right (by omega : 0 < n) (Nat.le_add_right _ _)).trans
    (hw.le.trans (Nat.pow_le_pow_left hl _)))

end Erdos699.Peaks.Eight.Quint.Geo
