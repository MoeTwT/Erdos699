module

public import Erdos699.EightGeoSignedBudget
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Tactic.Ring

/-!
# Excluding the degree twelve equality case by reduction modulo seven

A saturated vertical section and a saturated axis section give two product
formulas at their crossing. Compare this crossing with the endpoint in row
seven. Only the axis product at the endpoint is divisible by seven, owing
to the root at the origin. This forces eight positive multiplicities whose
weighted sum exceeds the available eleven units.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Geo
open MvPolynomial Finset Wide
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option exponentiation.threshold 1000000

namespace Twelve

variable {μ : GridPt → ℕ} {F : Biv}

def vertical (μ : GridPt → ℕ) (side : Bool) (t i : ℕ) : ℤ :=
  splitValue (range (t+1)) (fun s => μ (t,s)) (coord side t i)

def along (μ : GridPt → ℕ) (side : Bool) (i t : ℕ) : ℤ :=
  splitValue (range 8) (part μ side i) t

theorem crossing (hf : Prime F) (hd : F.totalDegree = 12)
    (hm : ∀ p : GridPt, ∀ e : Exp2, e 0 + e 1 < μ p → (shiftAt (center p) F).coeff e = 0)
    (hs : FullRows (sectionOrder μ) 12)
    (ha : ∀ side i, i ≤ 3 → mass μ side i = 12)
    (side : Bool) {t i : ℕ} (ht : t = 6 ∨ t = 7) (hi : i ≤ 3) :
    vertical μ side 7 0 * along μ side i t = vertical μ side t i * along μ side 0 7 := by
  obtain ⟨A,_,_,_,_,_,hv⟩ := vertical_moments hf hd (by decide)
  obtain ⟨B,_,_,_,_,_,hg⟩ := graph_moments hf hd (by decide) (slope side)
  have cross (u v : ℕ) (hu : u = 6 ∨ u = 7) (hv' : v ≤ 3) :
      A ≠ 0 ∧ A * vertical μ side u v = B * along μ side v u := by
    obtain ⟨hs',hx⟩ := hv (u:ℤ) (range (u+1)) (fun s => μ (u,s))
      (fun s _ => hm (u,s)) (hs u (by rcases hu with rfl|rfl <;> decide))
    obtain ⟨_,hy⟩ := hg (offset side v) (range 8) (part μ side v)
      (part_jets hm side v) (ha side v hv')
    specialize hy (u:ℤ)
    rw [coords side (show v ≤ u by omega)] at hy
    exact ⟨hs'.1,(hx (coord side u v)).symm.trans hy⟩
  obtain ⟨hA,h7⟩ := cross 7 0 (by decide) (by decide)
  have e := (cross t i ht hi).2
  apply mul_left_cancel₀ hA
  rw [← mul_assoc,h7,← mul_assoc A,e]
  ring

theorem prime7 : Prime (7:ℤ) := Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 7)

theorem endpoint (side : Bool) (he : μ (7,0) = 0) (he' : μ (7,7) = 0) :
    ¬(7:ℤ) ∣ vertical μ side 7 0 := by
  unfold vertical splitValue
  apply prime7.not_dvd_finsetProd
  intro r hr h
  have h' := prime7.dvd_of_dvd_pow h
  have hr' := mem_range.mp hr
  have e : r = 0 ∨ r = 7 := by
    cases side <;> simp [coord] at h' <;> omega
  have em : μ (7,r) = 0 := by rcases e with rfl|rfl <;> assumption
  simp only [em,pow_zero] at h
  exact prime7.not_dvd_one h

theorem origin (side : Bool) (h0 : sectionOrder μ 0 = 3) :
    (7:ℤ) ∣ along μ side 0 7 := by
  have ho : μ (0,0) = 3 := by simpa [sectionOrder] using h0
  unfold along splitValue
  apply (prime7.dvd_finsetProd_iff _).mpr
  refine ⟨0,by decide,?_⟩
  have h : part μ side 0 0 = 3 := by cases side <;> exact ho
  rw [h]
  decide

theorem forced (hf : Prime F) (hd : F.totalDegree = 12)
    (hm : ∀ p : GridPt, ∀ e : Exp2, e 0 + e 1 < μ p → (shiftAt (center p) F).coeff e = 0)
    (hs : FullRows (sectionOrder μ) 12)
    (ha : ∀ side i, i ≤ 3 → mass μ side i = 12)
    (h0 : sectionOrder μ 0 = 3) (he : μ (7,0) = 0) (he' : μ (7,7) = 0)
    (side : Bool) (t i : ℕ) (ht : t = 6 ∨ t = 7) (hi : i ≤ 3) (h7 : t = 7 → 0 < i) :
    0 < μ (t,coord side t i) := by
  have h : (7:ℤ) ∣ vertical μ side 7 0 * along μ side i t := by
    rw [crossing hf hd hm hs ha side ht hi]
    exact dvd_mul_of_dvd_right (origin side h0) _
  have hw := (prime7.dvd_or_dvd h).resolve_left (endpoint side he he')
  unfold along splitValue at hw
  obtain ⟨r,hr,hr'⟩ := (prime7.dvd_finsetProd_iff _).mp hw
  have hne : part μ side i r ≠ 0 := by
    intro e
    rw [e,pow_zero] at hr'
    exact prime7.not_dvd_one hr'
  have hir : i ≤ r := by by_contra e; simp [part,e] at hne
  have hv := prime7.dvd_of_dvd_pow hr'
  have hr8 := mem_range.mp hr
  have hrt : r = t := by omega
  subst r
  rw [part,ite_eq_left hir] at hne
  exact Nat.pos_of_ne_zero hne

end Twelve

open Twelve in
theorem no_twelve {n j : ℕ} {F : Biv} {μ : GridPt → ℕ}
    (hij : 8 < j) (hj : j ≤ n/2) (hn : 2^100000000 ≤ n)
    (hf : Prime F) (hd : F.totalDegree = 12) (hz : eval ![(n:ℤ),(j:ℤ)] F = 0)
    (hm : ∀ p : GridPt, ∀ e : Exp2, e 0 + e 1 < μ p → (shiftAt (center p) F).coeff e = 0)
    (hs : FullRows (sectionOrder μ) 12)
    (h0 : sectionOrder μ 0 = 3) (h1 : sectionOrder μ 1 = 4)
    (h2 : sectionOrder μ 2 = 4) (h5 : sectionOrder μ 5 = 3) : False := by
  obtain ⟨ha,he,he',ht⟩ := budget hf hd hm (cost_le hij hj hn hf hd hz hm) hs h0 h1 h2 h5
  have h := Twelve.forced hf hd hm hs ha h0 he he'
  have h60 : 0 < μ (6,0) := h false 6 0 (by decide) (by decide) (by decide)
  have h61 : 0 < μ (6,1) := h false 6 1 (by decide) (by decide) (by decide)
  have h65 : 0 < μ (6,5) := h true 6 1 (by decide) (by decide) (by decide)
  have h66 : 0 < μ (6,6) := h true 6 0 (by decide) (by decide) (by decide)
  have h71 : 0 < μ (7,1) := h false 7 1 (by decide) (by decide) (by decide)
  have h72 : 0 < μ (7,2) := h false 7 2 (by decide) (by decide) (by decide)
  have h75 : 0 < μ (7,5) := h true 7 2 (by decide) (by decide) (by decide)
  have h76 : 0 < μ (7,6) := h true 7 1 (by decide) (by decide) (by decide)
  unfold tail at ht
  omega

end Erdos699.Peaks.Eight.Quint.Geo
