module

public import Erdos699.EightGenusExtract
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The middle triple cannot support the full sixth section

Combine the moments of the four full sections to obtain a positive
linear form with norm squared 2202. Its value is at least fifty times
the degree, contrary to the genus inequality starting in degree ten.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Geo
open MvPolynomial Finset CutGrid
set_option Elab.async false
set_option maxHeartbeats 3500000

namespace CentralSix

private def free := triangleGrid.filter (fun p => p.1 ∈ ({3,4,6,7} : Finset ℕ))

private def weight : GridPt → ℕ
  | (3,0) | (3,3) => 13
  | (3,_) => 9
  | (4,0) | (4,4) => 1
  | (4,2) => 17
  | (4,_) => 13
  | (6,2) | (6,4) => 15
  | (6,3) => 11
  | (7,1) | (7,6) => 1
  | (7,2) | (7,5) => 9
  | (7,3) | (7,4) => 13
  | _ => 0

private theorem free_sum (f : GridPt → ℕ) :
    ∑ p ∈ free, f p = sectionOrder f 3 + sectionOrder f 4 +
        sectionOrder f 6 + sectionOrder f 7 := by
  rw [free,sum_filter,Cut.Price.grid_sum]
  simp [sum_range_succ,sectionOrder]

private theorem cone {d : ℕ} {μ : GridPt → ℕ} (hs : FullRows (sectionOrder μ) d)
    (hv : Vertical μ)
    (hc : ∀ s ∈ range 7, s ∉ ({2,3,4} : Finset ℕ) → μ (6,s) = 0) :
    50*d ≤ ∑ p ∈ free, weight p * μ p := by
  have h3 := hs 3 (by decide)
  have h4 := hs 4 (by decide)
  have h6 := hs 6 (by decide)
  have h7 := hs 7 (by decide)
  have h60 := hc 0 (by decide) (by decide)
  have h61 := hc 1 (by decide) (by decide)
  have h65 := hc 5 (by decide) (by decide)
  have h66 := hc 6 (by decide) (by decide)
  obtain ⟨a,b,c⟩ := hv
  rw [free_sum]
  norm_num [sectionOrder,fstRow,sndRow,Wide.first,Wide.second,sum_range_succ,
    weight,h60,h61,h65,h66] at h3 h4 h6 h7 a b c ⊢
  omega

private theorem contradiction {d : ℕ} {μ : GridPt → ℕ} (hd : 10 ≤ d)
    (hs : FullRows (sectionOrder μ) d) (hv : Vertical μ)
    (hg : (∑ p ∈ free, μ p * (μ p-1)) ≤ (d-1)*(d-2))
    (hc : ∀ s ∈ range 7, s ∉ ({2,3,4} : Finset ℕ) → μ (6,s) = 0) : False := by
  have hsq : (∑ p ∈ free, μ p ^ 2) ≤ d^2+d+2 := by
    have h (x : ℕ) : x^2 = x*(x-1)+x := by
      cases x with
      | zero => rfl
      | succ y => rw [Nat.succ_sub_one]; ring
    rw [sum_congr rfl (fun p (_ : p ∈ free) => h (μ p))]
    rw [sum_add_distrib,free_sum μ,hs 3 (by decide),hs 4 (by decide),
      hs 6 (by decide),hs 7 (by decide)]
    apply le_trans (Nat.add_le_add_right hg _)
    obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le (show 2 ≤ d by omega)
    rw [hz,show 2+z-1=z+1 by omega,show 2+z-2=z by omega]
    nlinarith
  have hnorm : (∑ p ∈ free, weight p ^ 2) = 2202 := by decide +kernel
  have hb := (Nat.pow_le_pow_left (cone hs hv hc) 2).trans
    ((sum_mul_sq_le_sq_mul_sq free weight μ).trans (Nat.mul_le_mul hnorm.le hsq))
  clear * - hd hb
  nlinarith [Nat.mul_le_mul_right d hd]

end CentralSix

theorem no_central_six {F : Biv} {μ : GridPt → ℕ} {n j d : ℕ}
    (hij : 8 < j) (hf : Prime F) (hd : F.totalDegree = d) (hd10 : 10 ≤ d)
    (hz : eval ![(n:ℤ),(j:ℤ)] F = 0)
    (hm : ∀ p : GridPt, ∀ e : Exp2, e 0 + e 1 < μ p → (shiftAt (center p) F).coeff e = 0)
    (hs : FullRows (sectionOrder μ) d)
    (hc : ∀ s ∈ range 7, s ∉ ({2,3,4} : Finset ℕ) → μ (6,s) = 0) : False := by
  have hq : (n,j) ∉ CentralSix.free := by
    intro h
    obtain ⟨⟨t,i⟩,ht,he⟩ := mem_image.mp (mem_filter.mp h).1
    obtain ⟨ht,hi⟩ := mem_sigma.mp ht
    have hi' : i = j := congrArg Prod.snd he
    have h1 : t < 8 := mem_range.mp ht
    have h2 : i < t+1 := mem_range.mp hi
    omega
  have hg := Cut.Price.genus_energy hf (by omega) hq hz (fun p _ => hm p)
  rw [hd] at hg
  exact CentralSix.contradiction hd10 hs (vertical hf hd (by omega) hm hs) hg hc

end Erdos699.Peaks.Eight.Quint.Geo
