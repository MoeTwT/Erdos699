module

public import Erdos699.EightPairMass

/-!
# Projecting a plane section of the joint digit set

The points (t,r,s) satisfy 0 ≤ r,s ≤ t ≤ 7. On a plane with a normal
in the indicated chamber, one of t, s, r+s-t takes at most five
consecutive values. The choice of coordinate is uniform over the section.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.JointForm

set_option Elab.async false
set_option maxHeartbeats 1600000

inductive Axis where
  | row
  | column
  | sum

def Axis.eval : Axis → ℤ → ℤ → ℤ → ℤ
  | .row, t, _, _ => t
  | .column, _, _, s => s
  | .sum, t, r, s => r+s-t

private theorem band {b L U : ℤ} (hb : 0 < b) (hw : U-L < 5*b) :
    ∃ l : ℤ, ∀ z : ℤ, L ≤ b*z → b*z ≤ U → l ≤ z ∧ z ≤ l+4 := by
  refine ⟨U/b-4, fun z hz hu => ?_⟩
  have h := (Int.le_ediv_iff_mul_le hb).mpr (by rw [mul_comm]; exact hu : z*b ≤ U)
  have hn : ¬z+5 ≤ U/b := by
    intro he
    have h' := (Int.le_ediv_iff_mul_le hb).mp he
    nlinarith
  omega

theorem projection {a b c d : ℤ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : 0 < b)
    (hc : 0 ≤ c) (hc' : 2*c ≤ a+b) :
    ∃ (A : Axis) (l : ℤ), ∀ t r s : ℤ, 0 ≤ r → r ≤ t → 0 ≤ s → s ≤ t →
      t ≤ 7 → a*r+b*s-c*t = d → l ≤ A.eval t r s ∧ A.eval t r s ≤ l+4 := by
  by_cases hd : 2*(a+b-c) < d
  · refine ⟨.row, 3, fun t r s hr hrt hs hst ht he => ?_⟩
    change 3 ≤ t ∧ t ≤ 3+4
    refine ⟨?_, by omega⟩
    by_contra! h
    have h₁ : 0 ≤ a+b-c := by omega
    nlinarith [mul_nonneg ha (sub_nonneg.mpr hrt), mul_nonneg hb.le (sub_nonneg.mpr hst),
      mul_nonneg h₁ (show 0 ≤ 2-t by omega)]
  by_cases hd' : d+7*c < 5*b
  · refine ⟨.column, 0, fun t r s hr hrt hs hst ht he => ?_⟩
    change 0 ≤ s ∧ s ≤ 0+4
    refine ⟨hs, ?_⟩
    by_contra! h
    nlinarith [mul_nonneg ha hr, mul_nonneg hc (sub_nonneg.mpr ht),
      mul_nonneg hb.le (show 0 ≤ s-5 by omega)]
  by_cases hca : c ≤ a
  · refine ⟨.sum, -2, fun t r s hr hrt hs hst ht he => ?_⟩
    change -2 ≤ r+s-t ∧ r+s-t ≤ -2+4
    constructor
    · apply le_of_mul_le_mul_left _ hb
      nlinarith [mul_nonneg (sub_nonneg.mpr hab) hr,
        mul_nonneg (show 0 ≤ b-c by omega) (sub_nonneg.mpr ht)]
    · by_cases ht' : 2 ≤ t
      · apply le_of_mul_le_mul_left _ hb
        nlinarith [mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hrt),
          mul_nonneg (sub_nonneg.mpr hca) (sub_nonneg.mpr ht')]
      · omega
  by_cases hcb : 7*c < 5*b
  · obtain ⟨l, hl⟩ := band (L := d) (U := d+7*c) hb (by omega)
    refine ⟨.column, l, fun t r s hr hrt hs hst ht he => hl s ?_ ?_⟩
    · nlinarith [mul_nonneg ha (sub_nonneg.mpr hrt),
        mul_nonneg (show 0 ≤ c-a by omega) (show 0 ≤ t by omega)]
    · nlinarith [mul_nonneg ha hr, mul_nonneg hc (sub_nonneg.mpr ht)]
  obtain ⟨l, hl⟩ := band (L := d-7*(b-c)) (U := d+7*(c-a)) hb (by omega)
  refine ⟨.sum, l, fun t r s hr hrt hs hst ht he => hl (r+s-t) ?_ ?_⟩
  · nlinarith [mul_nonneg (sub_nonneg.mpr hab) hr,
      mul_nonneg (show 0 ≤ b-c by omega) (sub_nonneg.mpr ht)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hrt),
      mul_nonneg (show 0 ≤ c-a by omega) (sub_nonneg.mpr ht)]

end Erdos699.Peaks.Eight.JointForm
