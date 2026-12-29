module

public import Erdos699.EightGeoSignedFourteen
import Mathlib.Tactic.Ring

/-!
# A congruence for the endpoints of row five

On four saturated parallel lines the sum of (7-t)(6-t), counted with
multiplicity, is a quadratic function of the offset. The combination
with coefficients 4,3,2,1 is divisible by five. The last two rows drop
out, so the only correction from the outside entries is twice the sum
of the endpoint orders of row five.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Geo
open Finset MvPolynomial Twelve SignedMoment
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 1000000

variable {μ : GridPt → ℕ} {F : Biv} {n j d : ℕ}

namespace SignedMoment

def sq (μ : GridPt → ℕ) (side : Bool) (i : ℕ) :=
  Wide.second (range 8) (part μ side i)

def q (μ : GridPt → ℕ) (side : Bool) (i : ℕ) :=
  ∑ t ∈ range 8, part μ side i t * (7-t) * (6-t)

def qsum (μ : GridPt → ℕ) (side : Bool) :=
  4*q μ side 0 + 3*q μ side 1 + 2*q μ side 2 + q μ side 3

private theorem q_eq (μ : GridPt → ℕ) (side : Bool) (i : ℕ) :
    q μ side i + 13*moment μ side i = sq μ side i + 42*mass μ side i := by
  simp [q,moment,sq,mass,Wide.first,Wide.second,sum_range_succ]
  ring

theorem square_eq (hf : Prime F) (hd : F.totalDegree = d) (hd2 : 2 ≤ d)
    (hm : ∀ p : GridPt, ∀ e : Exp2, e 0 + e 1 < μ p → (shiftAt (center p) F).coeff e = 0)
    (side : Bool) (ha : ∀ i, i ≤ 3 → mass μ side i = d) :
    sq μ side 0 + 3*sq μ side 2 = 3*sq μ side 1 + sq μ side 3 := by
  obtain ⟨A,_,_,D,E,G,hg⟩ := Wide.graph_moments hf hd hd2 (Twelve.slope side)
  have he (i : ℕ) (hi : i ≤ 3) :
      A ≠ 0 ∧ (sq μ side i : ℤ)*A^2 = D + offset side i*E + offset side i^2*G := by
    have h := (hg (offset side i) _ _ (part_jets hm side i) (ha i hi)).1
    exact ⟨h.1,h.2.2⟩
  apply Nat.cast_injective (R:=ℤ)
  apply mul_right_cancel₀ (pow_ne_zero 2 (he 0 (by decide)).1)
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,add_mul,mul_assoc]
  rw [(he 0 (by decide)).2,(he 1 (by decide)).2,
    (he 2 (by decide)).2,(he 3 (by decide)).2]
  cases side <;> simp [offset] <;> ring

theorem affine_eq (hf : Prime F) (hd : F.totalDegree = d) (hd2 : 2 ≤ d)
    (hm : ∀ p : GridPt, ∀ e : Exp2, e 0 + e 1 < μ p → (shiftAt (center p) F).coeff e = 0)
    (side : Bool) (ha : ∀ i, i ≤ 3 → mass μ side i = d) :
    moment μ side 0 + 3*moment μ side 2 = 3*moment μ side 1 + moment μ side 3 := by
  obtain ⟨A,D,E,_,_,_,hg⟩ := Wide.graph_moments hf hd hd2 (Twelve.slope side)
  have he (i : ℕ) (hi : i ≤ 3) :
      A ≠ 0 ∧ (moment μ side i : ℤ)*A = D + offset side i*E := by
    have h := (hg (offset side i) _ _ (part_jets hm side i) (ha i hi)).1
    exact ⟨h.1,h.2.1⟩
  apply Nat.cast_injective (R:=ℤ)
  apply mul_right_cancel₀ (he 0 (by decide)).1
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,add_mul,mul_assoc]
  rw [(he 0 (by decide)).2,(he 1 (by decide)).2,
    (he 2 (by decide)).2,(he 3 (by decide)).2]
  cases side <;> simp [offset] <;> ring

theorem qsum_eq (hf : Prime F) (hd : F.totalDegree = d) (hd2 : 2 ≤ d)
    (hm : ∀ p : GridPt, ∀ e : Exp2, e 0 + e 1 < μ p → (shiftAt (center p) F).coeff e = 0)
    (side : Bool) (ha : ∀ i, i ≤ 3 → mass μ side i = d) :
    qsum μ side = 5*(q μ side 0 + q μ side 2) := by
  have hq := square_eq hf hd hd2 hm side ha
  have hl := affine_eq hf hd hd2 hm side ha
  have h (i : ℕ) (hi : i ≤ 3) :
      q μ side i + 13*moment μ side i = sq μ side i + 42*d := by
    rw [q_eq,ha i hi]
  have h0 := h 0 (by decide)
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  have h3 := h 3 (by decide)
  unfold qsum
  clear * - hq hl h0 h1 h2 h3
  omega

theorem q_identity (μ : GridPt → ℕ) :
    qsum μ false + qsum μ true =
      336*sectionOrder μ 0 + 210*sectionOrder μ 1 + 120*sectionOrder μ 2 +
      60*sectionOrder μ 3 + 24*sectionOrder μ 4 + 6*sectionOrder μ 5 + 2*tail5 μ := by
  simp [qsum,q,tail5,sectionOrder,sum_range_succ,part,coord]
  ring

def occupiedCost (μ : GridPt → ℕ) :=
  33*sectionOrder μ 5 + 77*sectionOrder μ 1 + 91*sectionOrder μ 0 + 58*sectionOrder μ 2

theorem near (hf : Prime F) (hd : F.totalDegree = d) (hd2 : 2 ≤ d)
    (hm : ∀ p : GridPt, ∀ e : Exp2, e 0 + e 1 < μ p → (shiftAt (center p) F).coeff e = 0)
    (hc : cost μ ≤ d*87) (hs : FullRows (sectionOrder μ) d)
    (h : 76*d ≤ occupiedCost μ + 6) :
    (∀ side i, i ≤ 3 → mass μ side i = d) ∧ occupiedCost μ + 2*tail5 μ ≤ 76*d := by
  have hm' (side : Bool) (i : ℕ) : mass μ side i ≤ d :=
    Wide.line_order_le hf hd hd2 _ _ _ _ (part_jets hm side i)
  have ha := cost_identity μ
  rw [hs 3 (by decide),hs 4 (by decide),hs 6 (by decide),hs 7 (by decide)] at ha
  have h00 := hm' false 0
  have h01 := hm' false 1
  have h02 := hm' false 2
  have h03 := hm' false 3
  have h10 := hm' true 0
  have h11 := hm' true 1
  have h12 := hm' true 2
  have h13 := hm' true 3
  unfold occupiedCost at h ⊢
  unfold tail5
  refine ⟨?_,by omega⟩
  intro side i hi
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl|rfl|rfl|rfl <;>
    cases side <;> omega

theorem mod5 (hf : Prime F) (hd : F.totalDegree = d) (hd2 : 2 ≤ d)
    (hm : ∀ p : GridPt, ∀ e : Exp2, e 0 + e 1 < μ p → (shiftAt (center p) F).coeff e = 0)
    (hc : cost μ ≤ d*87) (hs : FullRows (sectionOrder μ) d)
    (h : 76*d ≤ occupiedCost μ + 6) :
    occupiedCost μ + 2*tail5 μ ≤ 76*d ∧
      5 ∣ 336*sectionOrder μ 0 + 210*sectionOrder μ 1 + 120*sectionOrder μ 2 +
        60*d + 24*d + 6*sectionOrder μ 5 + 2*tail5 μ := by
  obtain ⟨ha,hc'⟩ := near hf hd hd2 hm hc hs h
  have hw := q_identity μ
  rw [qsum_eq hf hd hd2 hm false (ha false),qsum_eq hf hd hd2 hm true (ha true),
    hs 3 (by decide),hs 4 (by decide)] at hw
  refine ⟨hc',?_⟩
  rw [← hw]
  exact dvd_add (dvd_mul_right _ _) (dvd_mul_right _ _)

end SignedMoment

theorem no_fourteen_5362 (hij : 8 < j) (hj : j ≤ n/2) (hn : 2^100000000 ≤ n)
    (hf : Prime F) (hd : F.totalDegree = 14) (hz : eval ![(n:ℤ),(j:ℤ)] F = 0)
    (hm : ∀ p : GridPt, ∀ e : Exp2, e 0 + e 1 < μ p → (shiftAt (center p) F).coeff e = 0)
    (hs : FullRows (sectionOrder μ) 14)
    (h0 : 6 ≤ sectionOrder μ 0) (h1 : 3 ≤ sectionOrder μ 1)
    (h2 : 2 ≤ sectionOrder μ 2) (h5 : 5 ≤ sectionOrder μ 5) : False := by
  have hc := SignedMoment.cost_le hij hj hn hf hd (by decide) hz hm
  obtain ⟨hu,hv⟩ := SignedMoment.mod5 hf hd (by decide) hm hc hs
    (by unfold occupiedCost; omega)
  unfold occupiedCost at hu
  clear * - h0 h1 h2 h5 hu hv
  have eqs : sectionOrder μ 0 = 6 ∧ sectionOrder μ 1 = 3 ∧
      sectionOrder μ 2 = 2 ∧ sectionOrder μ 5 = 5 := by clear hv; omega
  rw [eqs.1,eqs.2.1,eqs.2.2.1,eqs.2.2.2] at hv hu
  clear * - hu hv
  obtain ⟨k,hk⟩ := hv
  omega

theorem no_fifteen_3545 (hij : 8 < j) (hj : j ≤ n/2) (hn : 2^100000000 ≤ n)
    (hf : Prime F) (hd : F.totalDegree = 15) (hz : eval ![(n:ℤ),(j:ℤ)] F = 0)
    (hm : ∀ p : GridPt, ∀ e : Exp2, e 0 + e 1 < μ p → (shiftAt (center p) F).coeff e = 0)
    (hs : FullRows (sectionOrder μ) 15)
    (h0 : 4 ≤ sectionOrder μ 0) (h1 : 5 ≤ sectionOrder μ 1)
    (h2 : 5 ≤ sectionOrder μ 2) (h5 : 3 ≤ sectionOrder μ 5) : False := by
  have hc := SignedMoment.cost_le hij hj hn hf hd (by decide) hz hm
  obtain ⟨hu,hv⟩ := SignedMoment.mod5 hf hd (by decide) hm hc hs
    (by unfold occupiedCost; omega)
  unfold occupiedCost at hu
  clear * - h0 h1 h2 h5 hu hv
  have eqs : sectionOrder μ 0 = 4 ∧ sectionOrder μ 1 = 5 ∧
      sectionOrder μ 2 = 5 ∧ sectionOrder μ 5 = 3 := by clear hv; omega
  rw [eqs.1,eqs.2.1,eqs.2.2.1,eqs.2.2.2] at hv hu
  clear * - hu hv
  obtain ⟨k,hk⟩ := hv
  omega

end Erdos699.Peaks.Eight.Quint.Geo
