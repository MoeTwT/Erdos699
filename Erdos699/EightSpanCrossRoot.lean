module

public import Erdos699.EightSpanCrossProfile

/-!
# A quadratic certificate for two nearby rows

Each ordered pair of placements determines four simple contacts. Use a
polynomial A(X)+B(X)Y with deg A ≤ 2 and deg B = 1. At an integral zero,
B(X) divides the resultant. Two zero-resultant forms factor directly.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.ShortSpan.Three
open Nine

set_option Elab.async false
set_option maxHeartbeats 4000000

private def quad (a b c f g : ℤ) : Coeff := ⟨a,b,c,0,0,f,g,0,0⟩

private theorem nonzero {a b c f g x y : ℤ} (hx : 2^30 ≤ x)
    (hg : g ≠ 0) (hf : f.natAbs ≤ 126)
    (hr : a*g^2-b*f*g+c*f^2 ≠ 0) (hs : (a*g^2-b*f*g+c*f^2).natAbs ≤ 500000) :
    (quad a b c f g).val x y ≠ 0 := by
  intro hz
  have hd : g*x+f ∣ a*g^2-b*f*g+c*f^2 := by
    refine ⟨-(g*b+c*(g*x-f)+g^2*y), ?_⟩
    calc
      _ = a*g^2-b*f*g+c*f^2 - g^2*(quad a b c f g).val x y := by rw [hz]; ring
      _ = _ := by simp only [quad, Coeff.val]; ring
  have hh := (Int.natAbs_le_of_dvd_ne_zero hd hr).trans hs
  have hl : x.natAbs ≤ (g*x).natAbs := by
    rw [Int.natAbs_mul]
    exact Nat.le_mul_of_pos_left _ (Int.natAbs_pos.mpr hg)
  omega

theorem cross_form {u v : Quad} (hc : Cross u v) {x y : ℤ} (hx : 2^30 ≤ x) (hy : x ≤ y) :
    ∃ q : Coeff, q.contacts 1 u v ∧ q.val x y ≠ 0 ∧ |q.val x y| ≤ 2^30*(x*y) := by
  have h1 : x^2 ≤ x*y := by
    rw [sq]
    exact mul_le_mul_of_nonneg_left hy (by omega)
  have h2 := mul_le_mul_of_nonneg_right hx (by omega : 0 ≤ y)
  have h3 : 0 ≤ x^2 := sq_nonneg _
  rcases hc with ⟨h,h'⟩|⟨h,h'⟩
  · rcases h with rfl|rfl <;> rcases h' with rfl|rfl|rfl
    · refine ⟨quad (-252) 228 (-31) 126 (-71),by decide +kernel,?_,?_⟩
      · exact nonzero hx (by decide) (by decide) (by decide) (by decide)
      · rw [abs_le]; simp only [Coeff.val, quad, zero_mul, add_zero]; omega
    · refine ⟨quad (-270) 301 (-31) 54 (-79),by decide +kernel,?_,?_⟩
      · exact nonzero hx (by decide) (by decide) (by decide) (by decide)
      · rw [abs_le]; simp only [Coeff.val, quad, zero_mul, add_zero]; omega
    · refine ⟨quad (-102) (-37) 9 102 (-37),by decide +kernel,?_,?_⟩
      · exact nonzero hx (by decide) (by decide) (by decide) (by decide)
      · rw [abs_le]; simp only [Coeff.val, quad, zero_mul, add_zero]; omega
    · refine ⟨quad (-12) 8 (-1) 6 (-1),by decide +kernel,?_,?_⟩
      · simp only [Coeff.val, quad, zero_mul, add_zero]; omega
      · rw [abs_le]; simp only [Coeff.val, quad, zero_mul, add_zero]; omega
    · refine ⟨quad 10 (-9) (-1) (-2) 7,by decide +kernel,?_,?_⟩
      · exact nonzero hx (by decide) (by decide) (by decide) (by decide)
      · rw [abs_le]; simp only [Coeff.val, quad, zero_mul, add_zero]; omega
    · refine ⟨quad (-78) (-23) 31 78 (-43),by decide +kernel,?_,?_⟩
      · exact nonzero hx (by decide) (by decide) (by decide) (by decide)
      · rw [abs_le]; simp only [Coeff.val, quad, zero_mul, add_zero]; omega
  · rcases h with rfl|rfl|rfl <;> rcases h' with rfl|rfl
    · refine ⟨quad 150 (-137) 31 (-25) (-19),by decide +kernel,?_,?_⟩
      · exact nonzero hx (by decide) (by decide) (by decide) (by decide)
      · rw [abs_le]; simp only [Coeff.val, quad, zero_mul, add_zero]; omega
    · refine ⟨quad 10 (-7) 1 (-5) 1,by decide +kernel,?_,?_⟩
      · simp only [Coeff.val, quad, zero_mul, add_zero]; omega
      · rw [abs_le]; simp only [Coeff.val, quad, zero_mul, add_zero]; omega
    · refine ⟨quad 50 (-165) 31 (-50) 64,by decide +kernel,?_,?_⟩
      · exact nonzero hx (by decide) (by decide) (by decide) (by decide)
      · rw [abs_le]; simp only [Coeff.val, quad, zero_mul, add_zero]; omega
    · refine ⟨quad (-10) (-3) 1 10 (-4),by decide +kernel,?_,?_⟩
      · exact nonzero hx (by decide) (by decide) (by decide) (by decide)
      · rw [abs_le]; simp only [Coeff.val, quad, zero_mul, add_zero]; omega
    · refine ⟨quad 60 (-51) (-9) (-10) 44,by decide +kernel,?_,?_⟩
      · exact nonzero hx (by decide) (by decide) (by decide) (by decide)
      · rw [abs_le]; simp only [Coeff.val, quad, zero_mul, add_zero]; omega
    · refine ⟨quad (-20) 51 (-31) 10 16,by decide +kernel,?_,?_⟩
      · exact nonzero hx (by decide) (by decide) (by decide) (by decide)
      · rw [abs_le]; simp only [Coeff.val, quad, zero_mul, add_zero]; omega

end Erdos699.Peaks.Eight.ShortSpan.Three
