module

public import Erdos699.EightFiveSort
public import Erdos699.EightQuintLine

/-! # A sorted description of a split vertical section -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint
open MvPolynomial Finset

set_option Elab.async false

/-- Five units of local order on at least two labels give a sorted section
whose value is normalized by the same coefficient on every row. The
vanishing statement extends to all labels, including those of count zero. -/
theorem sorted_vertical {F : Biv} (ha : Prime F) (he : F.totalDegree = 5)
    {T : Finset ℕ} {t : ℕ} {m : ℕ → ℕ}
    (hc : 2 ≤ T.card) (ht : ∀ s ∈ T, s ≤ t) (hm : ∀ s ∈ T, 0 < m s)
    (h : ∀ s ∈ T, ∀ d : Exp2, d 0 + d 1 < m s →
      (shiftAt ![(t:ℤ),(s:ℤ)] F).coeff d = 0) (hs : ∑ s ∈ T, m s = 5) :
    F.coeff (expPair 0 5) ≠ 0 ∧
    ∃ R : Roots, R.sorted t ∧ R.count = T.card ∧
      (∀ y : ℤ, eval ![(t:ℤ),y] F = F.coeff (expPair 0 5) * R.val y) ∧
      ∀ s : ℕ, ∀ d : Exp2, d 0 + d 1 < R.labels.count s →
        (shiftAt ![(t:ℤ),(s:ℤ)] F).coeff d = 0 := by
  obtain ⟨hk, hv⟩ := vertical_split ha he (t:ℤ) T m h hs
  obtain ⟨R, hr, hsize, hval, hcnt⟩ := sorted_roots hc ht hm hs
  refine ⟨hk, R, hr, hsize, fun y => by rw [hv, hval], ?_⟩
  intro s d hd
  rw [hcnt] at hd
  split at hd
  next hst => exact h s hst d hd
  next => omega

end Erdos699.Peaks.Eight.Quint
