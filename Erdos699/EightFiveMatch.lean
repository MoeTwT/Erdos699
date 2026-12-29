module

public import Erdos699.EightFiveInterpolation
public import Erdos699.EightFiveLines
public import Erdos699.EightFiveTest

/-! # The repeated labels satisfy the integer tests

At a repeated root the local orders force both the value and the
linear X coefficient to vanish. The same affine quotient therefore
gives all the equations used by the finite test.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint
open MvPolynomial Finset FiveScan

set_option Elab.async false
set_option maxHeartbeats 1200000

theorem passes_sections {F : Biv} {K : ℤ} {A B C D : Roots} {u : ℕ}
    (ha : Prime F) (he : F.totalDegree = 5) (hk : K ≠ 0)
    (hu : u ≤ 1) (h0 : eval ![0,0] F = 0) (h1 : eval ![1,(u:ℤ)] F = 0)
    (fa : ∀ y : ℤ, eval ![3,y] F = K * A.val y)
    (fb : ∀ y : ℤ, eval ![4,y] F = K * B.val y)
    (fc : ∀ y : ℤ, eval ![6,y] F = K * C.val y)
    (fd : ∀ y : ℤ, eval ![7,y] F = K * D.val y)
    (hA : ∀ s : ℕ, ∀ d : Exp2, d 0 + d 1 < A.labels.count s →
      (shiftAt ![3,(s:ℤ)] F).coeff d = 0)
    (hB : ∀ s : ℕ, ∀ d : Exp2, d 0 + d 1 < B.labels.count s →
      (shiftAt ![4,(s:ℤ)] F).coeff d = 0)
    (hC : ∀ s : ℕ, ∀ d : Exp2, d 0 + d 1 < C.labels.count s →
      (shiftAt ![6,(s:ℤ)] F).coeff d = 0)
    (hD : ∀ s : ℕ, ∀ d : Exp2, d 0 + d 1 < D.labels.count s →
      (shiftAt ![7,(s:ℤ)] F).coeff d = 0) :
    FiveScan.passes A B C D u = true := by
  obtain ⟨b,hb⟩ := root_interpolation he.le fa fb fc fd h0 h1
  apply passes_of_equations (b:=b) hk (lineTest_true ha he hu h0 h1 hA hB hC hD)
  intro p hp
  have row {t : ℕ} {R : Roots} (ht : t ∈ ({3,4,6,7} : Finset ℕ))
      (hm : ∀ s : ℕ, ∀ d : Exp2, d 0 + d 1 < R.labels.count s →
        (shiftAt ![(t:ℤ),(s:ℤ)] F).coeff d = 0)
      (hp : p ∈ repeated t R) :
      K * (equation A B C D u p).1 + (equation A B C D u p).2 * b = 0 := by
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hp
    have h2 : 1 < R.labels.count s := of_decide_eq_true (List.mem_filter.mp hs).2
    apply hb t ht s
    · rw [← shiftAt_constant]
      apply hm
      simp only [zero_apply]
      omega
    apply hm
    simpa only [expPair_zero,expPair_one,Nat.add_zero] using h2
  simp only [marked,List.mem_append,or_assoc] at hp
  rcases hp with h|h|h|h
  · exact row (by decide) hA h
  · exact row (by decide) hB h
  · exact row (by decide) hC h
  exact row (by decide) hD h

end Erdos699.Peaks.Eight.Quint
