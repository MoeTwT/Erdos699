module

public import Erdos699.EightGeoSignedTwelve
import Mathlib.Tactic.Ring

/-!
# Outer entries and the first moments on four saturated lines

For affine first moments L, the sum of (4-i)L(i) from i=0 to i=3
is ten times L(1). Summing in the two directions makes the contribution
of row t equal to t(8-t) times its total, up to the outer entries.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Geo.SignedMoment
open MvPolynomial Finset Wide Twelve
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 1000000

variable {μ : GridPt → ℕ} {F : Biv} {n j d : ℕ}

theorem cost_le (hij : 8 < j) (hj : j ≤ n/2) (hn : 2^100000000 ≤ n)
    (hf : Prime F) (hd : F.totalDegree = d) (hd2 : 2 ≤ d) (hz : eval ![(n:ℤ),(j:ℤ)] F = 0)
    (hm : ∀ p : GridPt, ∀ e : Exp2, e 0 + e 1 < μ p → (shiftAt (center p) F).coeff e = 0) :
    cost μ ≤ d*87 := by
  obtain ⟨G,hg,hne,hk⟩ := signed87 hij hj hn
  have ht := separated (P:=triangleGrid) (μ:=μ) (k:=fun p =>
    FlatThree.P87.m p.1 - (FlatThree.P87.axis p.2 + FlatThree.P87.axis (p.1-p.2)))
    hf (by omega) hz hne (fun p _ => hm p) (by
      intro p hp
      obtain ⟨⟨t,s⟩,hs,rfl⟩ := mem_image.mp hp
      exact hk (t,s) (mem_range.mp (mem_sigma.mp hs).1)
        (Nat.le_of_lt_succ (mem_range.mp (mem_sigma.mp hs).2)))
  rw [triangleGrid,sum_image,sum_sigma,hd] at ht
  · exact ht.trans (Nat.mul_le_mul_left d hg)
  · rintro ⟨a,b⟩ _ ⟨c,d⟩ _ he
    have h₁ : a = c := congrArg Prod.fst he
    have h₂ : b = d := congrArg Prod.snd he
    rw [h₁,h₂]

theorem crossing (hf : Prime F) (hd : F.totalDegree = d) (hd2 : 2 ≤ d)
    (hm : ∀ p : GridPt, ∀ e : Exp2, e 0 + e 1 < μ p → (shiftAt (center p) F).coeff e = 0)
    (hs : FullRows (sectionOrder μ) d)
    (ha : ∀ side i, i ≤ 3 → mass μ side i = d)
    (side : Bool) {t i : ℕ} (ht : t = 6 ∨ t = 7) (hi : i ≤ 3) :
    vertical μ side 7 0 * along μ side i t = vertical μ side t i * along μ side 0 7 := by
  obtain ⟨A,_,_,_,_,_,hv⟩ := vertical_moments hf hd hd2
  obtain ⟨B,_,_,_,_,_,hg⟩ := graph_moments hf hd hd2 (slope side)
  have cross (u v : ℕ) (hu : u = 6 ∨ u = 7) (hv' : v ≤ 3) :
      A ≠ 0 ∧ A * vertical μ side u v = B * along μ side v u := by
    obtain ⟨hs',hx⟩ := hv (u:ℤ) (range (u+1)) (fun s => μ (u,s))
      (fun s _ => hm (u,s)) (hs u (by rcases hu with rfl|rfl <;> decide))
    obtain ⟨_,hy⟩ := hg (offset side v) (range 8) (part μ side v)
      (part_jets hm side v) (ha side v hv')
    specialize hy (u:ℤ)
    rw [Twelve.coords side (show v ≤ u by omega)] at hy
    exact ⟨hs'.1,(hx (coord side u v)).symm.trans hy⟩
  obtain ⟨hA,h7⟩ := cross 7 0 (by decide) (by decide)
  have e := (cross t i ht hi).2
  apply mul_left_cancel₀ hA
  rw [← mul_assoc,h7,← mul_assoc A,e]
  ring

theorem origin (side : Bool) (h0 : 0 < sectionOrder μ 0) :
    (7:ℤ) ∣ along μ side 0 7 := by
  have ho : 0 < μ (0,0) := by simpa [sectionOrder] using h0
  unfold along splitValue
  apply (prime7.dvd_finsetProd_iff _).mpr
  refine ⟨0,by decide,?_⟩
  have h : 0 < part μ side 0 0 := by cases side <;> exact ho
  exact (prime7.dvd_pow_iff_dvd h.ne').mpr (by decide)

theorem forced (hf : Prime F) (hd : F.totalDegree = d) (hd2 : 2 ≤ d)
    (hm : ∀ p : GridPt, ∀ e : Exp2, e 0 + e 1 < μ p → (shiftAt (center p) F).coeff e = 0)
    (hs : FullRows (sectionOrder μ) d)
    (ha : ∀ side i, i ≤ 3 → mass μ side i = d)
    (h0 : 0 < sectionOrder μ 0) (he : μ (7,0) = 0) (he' : μ (7,7) = 0)
    (side : Bool) (t i : ℕ) (ht : t = 6 ∨ t = 7) (hi : i ≤ 3) (h7 : t = 7 → 0 < i) :
    0 < μ (t,coord side t i) := by
  have h : (7:ℤ) ∣ vertical μ side 7 0 * along μ side i t := by
    rw [crossing hf hd hd2 hm hs ha side ht hi]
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

def moment (μ : GridPt → ℕ) (side : Bool) (i : ℕ) :=
  Wide.first (range 8) (part μ side i)

def total (μ : GridPt → ℕ) (side : Bool) :=
  4 * moment μ side 0 + 3 * moment μ side 1 + 2 * moment μ side 2 + moment μ side 3

theorem total_eq (hf : Prime F) (hd : F.totalDegree = d) (hd2 : 2 ≤ d)
    (hm : ∀ p : GridPt, ∀ e : Exp2, e 0 + e 1 < μ p → (shiftAt (center p) F).coeff e = 0)
    (side : Bool) (ha : ∀ i, i ≤ 3 → mass μ side i = d) :
    total μ side = 10 * moment μ side 1 := by
  obtain ⟨A,B,C,_,_,_,hg⟩ := graph_moments hf hd hd2 (slope side)
  have hm' (i : ℕ) (hi : i ≤ 3) :
      A ≠ 0 ∧ (moment μ side i : ℤ) * A = B + offset side i * C := by
    have h := (hg (offset side i) _ _ (part_jets hm side i) (ha i hi)).1
    exact ⟨h.1,h.2.1⟩
  have hn := (hm' 0 (by decide)).1
  apply Nat.cast_injective (R:=ℤ)
  apply mul_right_cancel₀ hn
  simp only [total,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,add_mul,mul_assoc]
  rw [(hm' 0 (by decide)).2,(hm' 1 (by decide)).2,
    (hm' 2 (by decide)).2,(hm' 3 (by decide)).2]
  cases side <;> simp [offset] <;> ring

def tail5 (μ : GridPt → ℕ) := μ (5,0) + μ (5,5)
def tail6 (μ : GridPt → ℕ) := 2*(μ (6,0) + μ (6,6)) + μ (6,1) + μ (6,5)
def tail7 (μ : GridPt → ℕ) :=
    3*(μ (7,0) + μ (7,7)) + 2*(μ (7,1) + μ (7,6)) + μ (7,2) + μ (7,5)

theorem tails (μ : GridPt → ℕ) : tail μ = tail5 μ + tail6 μ + tail7 μ := by
  simp only [tail,tail5,tail6,tail7,add_assoc]

theorem moment_identity (μ : GridPt → ℕ) :
    total μ false + total μ true =
      7*sectionOrder μ 1 + 12*sectionOrder μ 2 + 15*sectionOrder μ 3 +
      16*sectionOrder μ 4 + 15*sectionOrder μ 5 + 12*sectionOrder μ 6 +
      7*sectionOrder μ 7 + 5*tail5 μ + 6*tail6 μ + 7*tail7 μ := by
  simp [total,moment,Wide.first,tail5,tail6,tail7,sectionOrder,sum_range_succ,part,coord]
  ring

theorem lower (hf : Prime F) (hd : F.totalDegree = d) (hd2 : 2 ≤ d)
    (hm : ∀ p : GridPt, ∀ e : Exp2, e 0 + e 1 < μ p → (shiftAt (center p) F).coeff e = 0)
    (hs : FullRows (sectionOrder μ) d)
    (ha : ∀ side i, i ≤ 3 → mass μ side i = d)
    (h0 : 0 < sectionOrder μ 0) (he : μ (7,0) = 0) (he' : μ (7,7) = 0) :
    6 ≤ tail6 μ ∧ 6 ≤ tail7 μ := by
  have h := SignedMoment.forced hf hd hd2 hm hs ha h0 he he'
  have h60 : 0 < μ (6,0) := h false 6 0 (by decide) (by decide) (by decide)
  have h61 : 0 < μ (6,1) := h false 6 1 (by decide) (by decide) (by decide)
  have h65 : 0 < μ (6,5) := h true 6 1 (by decide) (by decide) (by decide)
  have h66 : 0 < μ (6,6) := h true 6 0 (by decide) (by decide) (by decide)
  have h71 : 0 < μ (7,1) := h false 7 1 (by decide) (by decide) (by decide)
  have h72 : 0 < μ (7,2) := h false 7 2 (by decide) (by decide) (by decide)
  have h75 : 0 < μ (7,5) := h true 7 2 (by decide) (by decide) (by decide)
  have h76 : 0 < μ (7,6) := h true 7 1 (by decide) (by decide) (by decide)
  unfold tail6 tail7
  omega

end Erdos699.Peaks.Eight.Quint.Geo.SignedMoment
