module

public import Erdos699.EightGeoSignedQuadratic
import Mathlib.Algebra.Prime.Lemmas
import Mathlib.Tactic.Ring

/-!
# Crossing at an endpoint with small order at its opposite endpoint

If an endpoint of row seven is absent, the section there contains at
most two factors of seven. Its crossing with the saturated axis through
the origin contains at least three. This forces every other crossing
with a saturated axis in the same direction.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Geo.SignedMoment
open MvPolynomial Finset Wide Twelve
set_option Elab.async false
set_option maxHeartbeats 1800000

variable {μ : GridPt → ℕ} {F : Biv} {d : ℕ}

private theorem small_endpoint (side : Bool) (hz : μ (7,coord side 7 0) = 0)
    (he : μ (7,0) + μ (7,7) ≤ 2) :
    ¬(7:ℤ)^3 ∣ vertical μ side 7 0 := by
  let u := coord (!side) 7 0
  let f (i : ℕ) := ((coord side 7 0:ℤ) - i)^μ (7,i)
  have hu : u ∈ range 8 := by cases side <;> decide
  have hu2 : μ (7,u) ≤ 2 := by cases side <;> simp [u,coord] <;> omega
  have hu' : ¬(7:ℤ)^3 ∣ f u := by
    unfold f
    rcases (show μ (7,u) = 0 ∨ μ (7,u) = 1 ∨ μ (7,u) = 2 by omega) with h|h|h <;>
      rw [h] <;> cases side <;> decide
  have ht : ¬(7:ℤ) ∣ ∏ i ∈ (range 8).erase u, f i := by
    apply prime7.not_dvd_finsetProd
    intro i hi h
    obtain ⟨hiu,hi'⟩ := mem_erase.mp hi
    have hi8 := mem_range.mp hi'
    have hs := prime7.dvd_of_dvd_pow h
    have he' : i = coord side 7 0 := by
      cases side <;> simp [u,coord] at hiu hs ⊢ <;> omega
    unfold f at h
    rw [he',hz,pow_zero] at h
    exact prime7.not_dvd_one h
  intro h
  change (7:ℤ)^3 ∣ ∏ i ∈ range 8, f i at h
  rw [← prod_erase_mul _ f hu] at h
  exact hu' (prime7.pow_dvd_of_dvd_mul_left 3 ht h)

private theorem large_origin (side : Bool) (h0 : 3 ≤ sectionOrder μ 0) :
    (7:ℤ)^3 ∣ along μ side 0 7 := by
  have ho : 3 ≤ μ (0,0) := by simpa [sectionOrder] using h0
  unfold along splitValue
  refine dvd_trans ?_ (dvd_prod_of_mem _ (by decide : 0 ∈ range 8))
  simpa only [Nat.cast_zero,Nat.cast_ofNat,sub_zero] using pow_dvd_pow (7:ℤ)
    (show 3 ≤ part μ side 0 0 by cases side <;> exact ho)

theorem crossing_lower (hf : Prime F) (hd : F.totalDegree = d) (hd2 : 2 ≤ d)
    (hm : ∀ p : GridPt, ∀ e : Exp2, e 0 + e 1 < μ p → (shiftAt (center p) F).coeff e = 0)
    (hs : FullRows (sectionOrder μ) d)
    (h0 : 3 ≤ sectionOrder μ 0) (he : μ (7,0) + μ (7,7) ≤ 2)
    (side : Bool) (t i : ℕ) (ht : t ∈ ({3,4,6,7} : Finset ℕ))
    (hi : i ≤ 2) (hne : t = 7 → 0 < i)
    (ha : mass μ side 0 = d) (hb : mass μ side i = d) :
    1 ≤ μ (7,coord side 7 0) + μ (t,coord side t i) := by
  by_cases hz : μ (7,coord side 7 0) = 0
  · obtain ⟨A,_,_,_,_,_,hv⟩ := vertical_moments hf hd hd2
    obtain ⟨B,_,_,_,_,_,hg⟩ := graph_moments hf hd hd2 (slope side)
    have cross (u v : ℕ) (hu : u ∈ ({3,4,6,7} : Finset ℕ)) (hv' : v ≤ u)
        (hs' : mass μ side v = d) :
        A ≠ 0 ∧ A * vertical μ side u v = B * along μ side v u := by
      obtain ⟨hs'',hx⟩ := hv (u:ℤ) (range (u+1)) (fun s => μ (u,s))
        (fun s _ => hm (u,s)) (hs u hu)
      obtain ⟨_,hy⟩ := hg (offset side v) (range 8) (part μ side v)
        (part_jets hm side v) hs'
      specialize hy (u:ℤ)
      rw [Twelve.coords side hv'] at hy
      exact ⟨hs''.1,(hx (coord side u v)).symm.trans hy⟩
    obtain ⟨hA,h7⟩ := cross 7 0 (by decide) (by decide) ha
    have e := (cross t i ht (by simp at ht; omega) hb).2
    have hx : vertical μ side 7 0 * along μ side i t = vertical μ side t i * along μ side 0 7 := by
      apply mul_left_cancel₀ hA
      rw [← mul_assoc,h7,← mul_assoc A,e]
      ring
    have h : (7:ℤ)^3 ∣ vertical μ side 7 0 * along μ side i t := by
      rw [hx]
      exact dvd_mul_of_dvd_right (large_origin side h0) _
    have hw : (7:ℤ) ∣ along μ side i t := by
      by_contra hh
      exact small_endpoint side hz he (prime7.pow_dvd_of_dvd_mul_right 3 hh h)
    unfold along splitValue at hw
    obtain ⟨r,hr,hr'⟩ := (prime7.dvd_finsetProd_iff _).mp hw
    have hnr : part μ side i r ≠ 0 := by
      intro e
      rw [e,pow_zero] at hr'
      exact prime7.not_dvd_one hr'
    have hir : i ≤ r := by by_contra e; simp [part,e] at hnr
    have hdiv := prime7.dvd_of_dvd_pow hr'
    have hr8 := mem_range.mp hr
    have hrt : r = t := by simp at ht; omega
    subst r
    rw [part,ite_eq_left hir] at hnr
    omega
  · omega

end Erdos699.Peaks.Eight.Quint.Geo.SignedMoment
