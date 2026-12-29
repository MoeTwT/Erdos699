module

public import Erdos699.EightSoloGridJetBox
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max

/-! # Injectivity of multiplication by a germ of given order in the truncated system -/

@[expose] public section
namespace Erdos699.Peaks.Eight.JointForm.SoloGrid.Contact
open Finset

set_option Elab.async false
set_option maxHeartbeats 2000000

variable {l k r : ℕ}

def shift (u z : Point) : Point := (u.1+z.1,u.2+z.2)

def w (f : Point → ℤ) (p : J k) : I l → ℤ
  | .inl u => if u.val = p.val then 1 else 0
  | .inr u => ∑ z ∈ tri 5, if shift u.val z = p.val then f z else 0

theorem weight_bound {E : ℕ} {f : Point → ℤ} (hf : ∀ z ∈ tri 5, (f z).natAbs ≤ 2^E)
    (p : J k) (i : I l) : (w f p i).natAbs ≤ 2^(E+4) := by
  cases i with
  | inl u =>
    rw [w]
    split
    · exact Nat.one_le_pow _ _ (by decide)
    simp
  | inr u =>
    rw [w]
    apply (Int.natAbs_sum_le _ _).trans
    refine le_trans (sum_le_sum (g:=fun _ => 2^E) ?_) ?_
    · intro z hz
      split
      · exact hf z hz
      simp
    rw [sum_const,nsmul_eq_mul,Nat.cast_id,mul_comm,pow_add]
    exact Nat.mul_le_mul_left _ (by decide +kernel)

private def wt (z : Point) := 13*(z.1+z.2)+z.2

def ExactOrder (f : Point → ℤ) (r : ℕ) : Prop :=
  (∀ z, f z ≠ 0 → r ≤ z.1+z.2) ∧ (∃ z, z.1+z.2 = r ∧ f z ≠ 0)

private theorem first {f : Point → ℤ} (hr : r < 5) (hf : ExactOrder f r) :
    ∃ d : Point, d.1+d.2 = r ∧ f d ≠ 0 ∧
      ∀ z : Point, f z ≠ 0 → z ≠ d → wt d < wt z := by
  let S := (tri 5).filter (fun z => z.1+z.2 = r ∧ f z ≠ 0)
  have hs : S.Nonempty := by
    obtain ⟨z,hz,hne⟩ := hf.2
    exact ⟨z,mem_filter.mpr ⟨mem_tri.mpr (by omega),hz,hne⟩⟩
  obtain ⟨d,hd,hmin⟩ := exists_min_image _ (fun z => z.2) hs
  obtain ⟨hd',hfd⟩ := (mem_filter.mp hd).2
  refine ⟨d,hd',hfd,?_⟩
  intro z hz hne
  have he := hf.1 z hz
  unfold wt
  rcases he.eq_or_lt with h|h
  · have hl := hmin z (mem_filter.mpr ⟨mem_tri.mpr (by omega),h.symm,hz⟩)
    rw [ne_eq,Prod.ext_iff] at hne
    omega
  omega

theorem left_nonzero {f : Point → ℤ} (hr : r < 5) (hk : l+r ≤ k)
    (hf : ExactOrder f r) {c : I l → ℤ} (hne : ∃ i, c i ≠ 0)
    (hz : ∀ p : J k, ∑ i, c i*w f p i = 0) : ∃ u : A, c (.inl u) ≠ 0 := by
  by_contra! ha
  have hb : (univ.filter fun u : B l => c (.inr u) ≠ 0).Nonempty := by
    obtain ⟨i,hi⟩ := hne
    cases i with
    | inl u => exact False.elim (hi (ha u))
    | inr u => exact ⟨u,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  obtain ⟨d,hd,hfd,hle⟩ := first hr hf
  obtain ⟨u,hu,hmin⟩ := exists_min_image _ (fun u : B l => wt u.val) hb
  have hu' := (mem_filter.mp hu).2
  have hdeg := mem_tri.mp u.property
  let p : J k := ⟨shift u.val d,mem_tri.mpr (by unfold shift; dsimp; omega)⟩
  have h := hz p
  rw [Fintype.sum_sum_type] at h
  simp only [ha,zero_mul,sum_const_zero,zero_add] at h
  have hdiag : w f p (.inr u) = f d := by
    rw [w,sum_eq_single_of_mem d (mem_tri.mpr (by omega))]
    · exact ite_eq_left rfl
    intro z _ hz'
    exact ite_eq_right (by
      intro he
      change shift u.val z = shift u.val d at he
      exact hz' (by simpa [shift,Prod.ext_iff] using he))
  have hoff (v : B l) (_ : v ∈ univ) (hv : v ≠ u) : c (.inr v)*w f p (.inr v) = 0 := by
    by_cases hv' : c (.inr v) = 0
    · rw [hv',zero_mul]
    have hl := hmin v (mem_filter.mpr ⟨mem_univ _,hv'⟩)
    apply mul_eq_zero_of_right
    rw [w]
    apply sum_eq_zero
    intro z _
    split
    next he =>
      change shift v.val z = shift u.val d at he
      have hzd : z ≠ d := by
        rintro rfl
        apply hv
        apply Subtype.ext
        rw [Prod.ext_iff]
        simpa [shift] using he
      by_contra hf
      have ht := hle z hf hzd
      simp only [shift,Prod.mk.injEq] at he
      unfold wt at hl ht
      omega
    rfl
  rw [sum_eq_single_of_mem u (mem_univ _) hoff,hdiag] at h
  exact (mul_ne_zero hu' hfd) h

end Erdos699.Peaks.Eight.JointForm.SoloGrid.Contact
