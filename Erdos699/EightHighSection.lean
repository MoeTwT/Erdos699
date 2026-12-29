module

public import Erdos699.EightHighPower
public import Erdos699.EightLongSection
public import Erdos699.EightBalanceConclusion
public import Erdos699.EightContactRows
public import Erdos699.EightMorePoints
public import Erdos699.EightWideLine
public import Erdos699.EightPeakBoundary
import all Erdos699.EightFiveSection

/-! # Simultaneous contact on strong marks through degree twenty -/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Geo.High
open Finset MvPolynomial ShortSpan

set_option Elab.async false
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 1000000000

structure Equation (n j H : ℕ) (F : Biv) (μ : GridPt → ℕ) : Prop where
  prime : Prime F
  lo : 9 ≤ F.totalDegree
  hi : F.totalDegree ≤ 20
  hlo : 3000 ≤ H
  hhi : H ≤ 4100
  height : ∀ e, (F.coeff e).natAbs ≤ 2^(H-100)
  root : eval ![(n:ℤ),(j:ℤ)] F = 0
  upper : ∀ p, ∃ d ∈ (shiftAt (center p) F).support, d 0 + d 1 ≤ μ p
  lower : ∀ p, ∀ d : Exp2, d 0 + d 1 < μ p → (shiftAt (center p) F).coeff d = 0

variable {n j H : ℕ} {F : Biv} {μ : GridPt → ℕ}

theorem equation_of_prime (hf : Prime F) (hd : 9 ≤ F.totalDegree) (hi : F.totalDegree ≤ 20)
    (hl : 3000 ≤ H) (hh : H ≤ 4100) (hb : ∀ e, (F.coeff e).natAbs ≤ 2^(H-100))
    (hz : eval ![(n:ℤ),(j:ℤ)] F = 0) : ∃ μ, Equation n j H F μ := by
  choose μ hu hv using fun p : GridPt => local_order hf.ne_zero (center p)
  exact ⟨μ,hf,hd,hi,hl,hh,hb,hz,hu,hv⟩

variable (c : Equation n j H F μ)
include c

def restrictOrder (n j : ℕ) (μ : GridPt → ℕ) (p : GridPt) :=
  if p ∈ points n j then μ p else 0

omit c in
theorem masked {t : ℕ} (ht : t < 8)
    (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j)) :
    sectionOrder (restrictOrder n j μ) t = ∑ p ∈ rowPoints n j t, μ p := by
  rw [sectionOrder, rowPoints_sum]
  have hu : Solo.strongMarks n j t ⊆ range (t+1) :=
    fun _ hs => mem_range.mpr (Nat.lt_succ_of_le
      (Quartic025.mark_le hij hj hbad ht (mem_filter.mp hs).1))
  have he (s) : restrictOrder n j μ (t,s) = if s ∈ Solo.strongMarks n j t then μ (t,s) else 0 := by
    simp [restrictOrder,mem_points,ht]
  simp only [he,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hu]

theorem restricted (p : GridPt) (e : Exp2) (he : e 0 + e 1 < restrictOrder n j μ p) :
    (shiftAt (center p) F).coeff e = 0 := by
  apply c.lower
  unfold restrictOrder at he
  split at he <;> omega

theorem section_le (t : ℕ) : sectionOrder (restrictOrder n j μ) t ≤ F.totalDegree :=
  Wide.vertical_order_le c.prime rfl ((by decide : 2 ≤ 9).trans c.lo) t
    (range (t+1)) (fun s => restrictOrder n j μ (t,s)) (fun s _ => restricted c (t,s))

variable (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3))
include hij hj hbad hr

theorem section_product {t K b e : ℕ} (ht : t < 8) (hk : 21 ≤ K) (hk' : K ≤ 2000)
    (hb : F.totalDegree ≤ b) (hb' : b ≤ 1000) (hh : 3*b ≤ H)
    (hg : (H+25)*((rowPoints n j t).card*(K*(K+1)/2)) + 24000000*(K*sectionOrder (restrictOrder n j μ) t) <
      24000000*((b+1)*(b+2)/2 - (b-F.totalDegree+1)*(b-F.totalDegree+2)/2))
    (he : 70000+b*1000000 ≤ e*K) :
    (∏ p ∈ rowPoints n j t, Nat.gcd (n-p.1) (j-p.2))^1000000 < n^e := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : K ≠ 0)
  have hw := section_le c t
  have hs := masked (μ:=μ) ht hij hj hbad
  have ht' := (rowPoints_le hij hj hbad ht).trans (show t+1 ≤ 8 by omega)
  exact HighContact.product_bound (P:=rowPoints n j t) (k:=k) (b:=b) (μ:=μ)
    (PeakBoundary.triple_large hij hj hbad hr) hij hj ((by decide : 100 ≤ 3000).trans c.hlo)
    c.hhi hh c.prime c.hi c.height c.root
    (fun p hp => point_bounds hij hj hbad p (rowPoints_subset ht hp))
    (fun p _ => c.upper p) hb hb' (fun p hp =>
      (single_le_sum (f:=μ) (fun _ _ => Nat.zero_le _) hp).trans
        (hs.ge.trans (hw.trans (c.hi.trans (by omega))))) (by
      have h1 := Nat.mul_le_mul hk' (Nat.succ_le_succ hk')
      exact (Nat.mul_le_mul ht' (Nat.div_le_div_right h1)).trans (by decide))
    (by rw [← hs]; exact hg)
    ((Nat.mul_le_mul hk' (Nat.mul_le_mul ht' ht')).trans (by decide)) he

end Erdos699.Peaks.Eight.Quint.Geo.High
