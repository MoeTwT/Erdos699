module

public import Erdos699.EightDoubleBox
import Erdos699.EightFiveMoments
import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# Integral factor heights for degree fifteen

At each point of the sixteen by sixteen grid, a factor value divides at
least one nonzero translated coefficient of the original polynomial.
An integer inverse Vandermonde matrix, scaled by 15!, recovers the
coefficients of the factor from these values, with no division in ℤ.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint
open MvPolynomial Finset

set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
set_option exponentiation.threshold 5000

theorem shift_height15 {F : Biv} (df : F.totalDegree ≤ 15)
    (bf : ∀ d, (F.coeff d).natAbs ≤ 2^3700) (p : Fin 2 → ℤ)
    (hp : ∀ i, (p i).natAbs ≤ 15) (d : Exp2) :
    ((shiftAt p F).coeff d).natAbs ≤ 2^3770 := by
  have hc : F.support.card ≤ 136 := (card_le_card (support_le df)).trans
    (by rw [indices_card]; decide +kernel)
  conv_lhs => rw [as_sum F, map_sum, MvPolynomial.coeff_sum]
  refine (Int.natAbs_sum_le _ _).trans ?_
  have hC (z : ℤ) : shiftAt p (C z) = C z := aeval_C _ _
  calc
    _ ≤ ∑ _m ∈ F.support, (2^3700 * 16^15 : ℕ) := by
      apply sum_le_sum
      intro m hm
      have he : (monomial m (F.coeff m) : Biv) = C (F.coeff m) * monomial m 1 := by
        rw [C_mul_monomial, mul_one]
      rw [he, map_mul, hC, coeff_C_mul, Int.natAbs_mul]
      exact Nat.mul_le_mul (bf m) ((translate_monomial_le hp m d).trans
        (Nat.pow_le_pow_right (by decide) (mem_indices.mp (support_le df hm))))
    _ = F.support.card * (2^3700 * 16^15) := by rw [sum_const, smul_eq_mul]
    _ ≤ 136 * (2^3700 * 16^15) := Nat.mul_le_mul_right _ hc
    _ ≤ 2^3770 := by decide +kernel

namespace Fifteen

/-- Row i is the coefficient of X^i in the sixteen Lagrange polynomials
on 0 through 15, multiplied by 15! -/
private def weights : ℕ → List ℤ
  | 0 => [1307674368000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 1 => [-4339163001600, 19615115520000, -68652904320000, 198330612480000, -446243878080000, 785389225420800, -1090818368640000, 1202126365440000, -1051860569760000, 727212245760000, -392694612710400, 162270501120000, -49582653120000, 10561985280000, -1401079680000, 87178291200]
  | 2 => [6165817614720, -45472329504000, 193479605424000, -591996184416000, 1369178404776000, -2449023453676800, 3437782075728000, -3817198221408000, 3358831668192000, -2332255397472000, 1263781188109440, -523698817824000, 160394709384000, -34234625376000, 4549026096000, -283465647360]
  | 3 => [-5056995703824, 47014934716800, -226965622060800, 737816943427200, -1761790659829200, 3213385368665472, -4570355847657600, 5122834018473600, -4539775585316400, 3169740196022400, -1725216910889472, 717512929660800, -220421025442800, 47167401859200, -6281302723200, 392156797824]
  | 4 => [2706813345600, -28840000840560, 152009463420360, -521038700604240, 1285252118972640, -2394554545983600, 3456651274996920, -3916990476519120, 3500248971098880, -2460058144624080, 1346094118769400, -562298746005360, 173376001649760, -37216703618640, 4969545202440, -310989260400]
  | 5 => [-1009672107080, 11762199343440, -66102968933820, 236853790547920, -602387024442840, 1146801186170640, -1681824919955180, 1928764771773840, -1739761863479640, 1231949183344880, -678246635806740, 284772860976240, -88185339216520, 18999899820720, -2545189641540, 159721605680]
  | 6 => [272803210680, -3382882262760, 19956301154790, -74182339391160, 193953850430340, -377048830278120, 561930662663370, -652639319612280, 594684768197520, -424606634732280, 235379870175450, -99402687744360, 30934622458740, -6693513186360, 899992283190, -56663366760]
  | 7 => [-54631129553, 709165897440, -4344017983305, 16647707156080, -44605633036965, 88435842278784, -133908234465005, 157549905873360, -145100486566035, 104530381635680, -58384817149659, 24815790439440, -7765903200055, 1688524918080, -228003991215, 14409322928]
  | 8 => [8207628000, -110301045855, 696125309880, -2736485596845, 7491464700720, -15124287953775, 23253428157960, -27714487542885, 25806354013440, -18766491308565, 10567246489800, -4523245581855, 1424271728880, -311364898845, 42247353720, -2681453775]
  | 9 => [-928095740, 12813374145, -82837815060, 332661714385, -927986879820, 1904643786045, -2970958330340, 3585942662445, -3376216520820, 2479187425715, -1408026039420, 607287876195, -192516584260, 42341233935, -5776219020, 368411615]
  | 10 => [78558480, -1108061955, 7306118820, -29873949105, 84715951320, -176485544235, 279026808060, -340907632065, 324509945760, -240659083665, 137904546780, -59960255355, 19147248120, -4239139905, 581801220, -37312275]
  | 11 => [-4899622, 70315245, -471260790, 1956719765, -5629093470, 11885114241, -19026397390, 23516598105, -22626734130, 16947345415, -9800656866, 4297460895, -1383071690, 308423115, -42612570, 2749747]
  | 12 => [218400, -3179085, 21599760, -90869415, 264722640, -565690125, 916035120, -1144638495, 1112791680, -841695855, 491290800, -217320285, 70521360, -15849015, 2205840, -143325]
  | 13 => [-6580, 96915, -666120, 2834195, -8348340, 18033015, -29509480, 37252215, -36576540, 27932905, -16456440, 7345065, -2404220, 544845, -76440, 5005]
  | 14 => [120, -1785, 12390, -53235, 158340, -345345, 570570, -727155, 720720, -555555, 330330, -148785, 49140, -11235, 1590, -105]
  | 15 => [-1, 15, -105, 455, -1365, 3003, -5005, 6435, -6435, 5005, -3003, 1365, -455, 105, -15, 1]
  | _ => []

private def w (i k : ℕ) : ℤ := (weights i).getD k 0

private theorem moments :
    ∀ i ∈ range 16, ∀ j ∈ range 16, (∑ k ∈ range 16, w i k * (k:ℤ)^j) =
      if j = i then 1307674368000 else 0 := by decide +kernel

private theorem weight_bound :
    ∀ i ∈ range 16, ∀ k ∈ range 16, (w i k).natAbs ≤ 2^56 := by decide +kernel


private def pt (k : ℕ × ℕ) := ![(k.1 : ℤ), (k.2 : ℤ)]

private def coeffWeight (e : Exp2) (k : ℕ × ℕ) : ℤ := w (e 0) k.1 * w (e 1) k.2

private theorem project {e d : Exp2} (he : e 0 + e 1 ≤ 15) (hd : d 0 + d 1 ≤ 15)
    (a : ℤ) :
    (∑ k ∈ range 16 ×ˢ range 16, coeffWeight e k *
      (a * (k.1:ℤ)^(d 0) * (k.2:ℤ)^(d 1))) =
      if d = e then a * (1307674368000 * 1307674368000) else 0 := by
  have hx := moments (e 0) (mem_range.mpr (by omega)) (d 0) (mem_range.mpr (by omega))
  have hy := moments (e 1) (mem_range.mpr (by omega)) (d 1) (mem_range.mpr (by omega))
  calc
    _ = a * (∑ x ∈ range 16, w (e 0) x * (x:ℤ)^(d 0)) *
        (∑ y ∈ range 16, w (e 1) y * (y:ℤ)^(d 1)) := by
      rw [sum_product]
      conv_rhs => lhs; rw [Finset.mul_sum]
      rw [Finset.sum_mul]
      apply sum_congr rfl
      intro x _
      rw [Finset.mul_sum]
      apply sum_congr rfl
      intro y _
      simp only [coeffWeight]
      ring
    _ = _ := by
      rw [hx, hy]
      by_cases h : d = e
      · subst d; simp [mul_assoc]
      by_cases h0 : d 0 = e 0
      · have h1 : d 1 ≠ e 1 := by
          intro h1
          apply h
          ext i
          rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
          · exact h0
          · exact h1
        simp [h1, h]
      simp [h0, h]

private theorem recover {A : Biv} (da : A.totalDegree ≤ 15)
    {e : Exp2} (he : e ∈ A.support) :
    (∑ k ∈ range 16 ×ˢ range 16, coeffWeight e k * eval (pt k) A) =
      A.coeff e * (1307674368000 * 1307674368000) := by
  simp only [pt, eval_xy_sum, Finset.mul_sum]
  rw [sum_comm, sum_eq_single_of_mem e he]
  · rw [project (mem_indices.mp (support_le da he)) (mem_indices.mp (support_le da he)),
      ite_eq_left rfl]
  · intro d hd hne
    rw [project (mem_indices.mp (support_le da he)) (mem_indices.mp (support_le da hd)),
      ite_eq_right hne]

theorem grid_height {A : Biv} (da : A.totalDegree ≤ 15)
    (h : ∀ p : Fin 2 → ℤ, (∀ i, (p i).natAbs ≤ 15) → (eval p A).natAbs ≤ 2^3770) :
    ∀ e, (A.coeff e).natAbs ≤ 2^4000 := by
  intro e
  by_cases he : e ∈ A.support
  · have he' := mem_indices.mp (support_le da he)
    have hb (k) (hk : k ∈ range 16 ×ˢ range 16) :
        (coeffWeight e k * eval (pt k) A).natAbs ≤ 2^56 * 2^56 * 2^3770 := by
      obtain ⟨hx, hy⟩ := mem_product.mp hk
      rw [coeffWeight, Int.natAbs_mul, Int.natAbs_mul]
      refine Nat.mul_le_mul (Nat.mul_le_mul (weight_bound (e 0) (mem_range.mpr (by omega)) _ hx)
        (weight_bound (e 1) (mem_range.mpr (by omega)) _ hy)) (h _ ?_)
      intro i
      rw [mem_range] at hx hy
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> simp [pt] <;> omega
    have hb' := (Int.natAbs_sum_le _ _).trans (sum_le_sum hb)
    rw [recover da he, Int.natAbs_mul, sum_const, smul_eq_mul, card_product,
      card_range] at hb'
    refine (Nat.le_mul_of_pos_right _ (by decide :
      0 < ((1307674368000:ℤ) * 1307674368000).natAbs)).trans (hb'.trans ?_)
    decide +kernel
  rw [notMem_support_iff.mp he]
  exact Nat.zero_le _

end Fifteen

/-- All integral factors of a nonzero bounded equation of degree at most fifteen have bounded coefficients. -/
theorem factor_height15 {F A : Biv} (hf : F ≠ 0) (df : F.totalDegree ≤ 15)
    (bf : ∀ d, (F.coeff d).natAbs ≤ 2^3700) (had : A ∣ F) :
    ∀ d, (A.coeff d).natAbs ≤ 2^4000 := by
  apply Fifteen.grid_height ((totalDegree_le_of_dvd_of_isDomain had hf).trans df)
  intro p hp
  exact factor_eval_le hf had p (shift_height15 df bf p hp)

end Erdos699.Peaks.Eight.Quint
