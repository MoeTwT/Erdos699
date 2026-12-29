module

public import Erdos699.EightThirteenCaps
import all Erdos699.EightWeightedBox
import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Log

/-!
# Small equations through degree twenty

Up to degree fifteen we can afford one free coefficient. The larger
systems leave two coefficients free. In degree twenty, the 231 centered
columns have total cost 5725 bits. The 229 equations add another 1832
bits, so two free columns of 3779 bits each suffice.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.TwentyFour
open MvPolynomial Finset Solo ShortSpan Centered

set_option Elab.async false
set_option exponentiation.threshold 1000000000
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

def Root20 (n j : ℕ) := ∃ F : Biv, F ≠ 0 ∧ F.totalDegree ≤ 20 ∧
  (∀ d, (F.coeff d).natAbs ≤ 2^3825) ∧ eval ![(n:ℤ),(j:ℤ)] F = 0

def budget (k : ℕ) := Multi.triangle k - (if k ≤ 15 then 1 else 2)

private theorem entries : ∀ i ∈ range 21, ∀ j ∈ range (21-i),
    cost i * cost j ≤ 2^(bits i j) ∧ bits i j ≤ 38 := by
  decide +kernel

private theorem entry {d : Exp2} (hd : d ∈ indices 20) :
    cost (d 0) * cost (d 1) ≤ 2^(bits (d 0) (d 1)) ∧ bits (d 0) (d 1) ≤ 38 := by
  have := mem_indices.mp hd
  exact entries _ (mem_range.mpr (by omega)) _ (mem_range.mpr (by omega))

private theorem all_rooms : ∀ k ∈ range 21,
    (3779 + 8) * budget k < ∑ i ∈ range (k+1), ∑ j ∈ range (k+1-i), (3779 - bits i j) := by
  decide +kernel

private theorem room {k : ℕ} (hk : k ≤ 20) :
    (3779 + 8) * budget k < ∑ d ∈ indices k, (3779 - bits (d 0) (d 1)) := by
  rw [indices,sum_image]
  · simp only [coords,sum_sigma,expPair_zero,expPair_one]
    exact all_rooms k (mem_range.mpr (by omega))
  rintro ⟨a,b⟩ _ ⟨c,d⟩ _ he
  have h0 := congrArg (fun e : Exp2 => e 0) he
  have h1 := congrArg (fun e : Exp2 => e 1) he
  simp at h0 h1
  subst c d
  rfl

private theorem combine_bound20 {k R : ℕ} {a : Exp2 → ℤ}
    (ha : ∀ i ∈ indices k, (a i).natAbs ≤ 2^R)
    (hb : ∀ i ∈ indices k, cost (i 0)*cost (i 1) ≤ 2^38)
    (hc : (indices k).card ≤ 2^8) : bound (combine (indices k) a) (2^(R+46)) := by
  intro d
  rw [combine,coeff_sum]
  refine (Int.natAbs_sum_le _ _).trans ?_
  refine (sum_le_sum (g:=fun _ => 2^R*2^38) (fun i hi => ?_)).trans ?_
  · rw [coeff_C_mul,Int.natAbs_mul]
    exact Nat.mul_le_mul (ha _ hi) ((basic_bound _ _).trans (hb _ hi))
  rw [sum_const,smul_eq_mul]
  refine (Nat.mul_le_mul_right _ hc).trans_eq ?_
  rw [← pow_add,← pow_add,show 8+(R+38)=R+46 by omega]

theorem interpolate {k : ℕ} (hk : k ≤ 20) {S : Finset GridPt} {m : GridPt → ℕ}
    (hg : ∀ p ∈ S, p.1 < 8 ∧ p.2 < 8)
    (ht : (∑ p ∈ S, m p * (m p + 1) / 2) ≤ budget k) :
    ∃ F : Biv, F ≠ 0 ∧ F.totalDegree ≤ k ∧ (∀ d, (F.coeff d).natAbs ≤ 2^3825) ∧
      ∀ p ∈ S, ∀ d : Exp2, d 0 + d 1 < m p → (shiftAt (center p) F).coeff d = 0 := by
  let J := S.sigma fun p => jetIndices (m p)
  let H (d : Exp2) := bits (d 0) (d 1)
  have hl : (indices k).card < 2^8 := by
    rw [Multi.size,Multi.triangle]
    exact (Nat.div_le_div_right (Nat.mul_le_mul (Nat.add_le_add_right hk 1)
      (Nat.add_le_add_right hk 2))).trans_lt (by decide)
  let hentry := fun {d : Exp2} (hd : d ∈ indices k) => entry (d:=d)
    (mem_indices.mpr ((mem_indices.mp hd).trans hk))
  have hh (d : Exp2) (hd : d ∈ indices k) : H d ≤ 3779 :=
    (hentry hd).2.trans (by decide)
  have hr : (3779+8)*J.card < ∑ d ∈ indices k, (3779-H d) := by
    simp only [J,card_sigma,jetIndices_card]
    exact (Nat.mul_le_mul_left _ ht).trans_lt (room hk)
  let M (d : Exp2) (x : Σ _p : GridPt, Exp2) := (shiftAt (center x.1) (Centered.basis d)).coeff x.2
  have hM (d) (hd : d ∈ indices k) (x) (hx : x ∈ J) : (M d x).natAbs ≤ 2^(H d) := by
    obtain ⟨hu,hv⟩ := hg x.1 (mem_sigma.mp hx).1
    have hp (i : Fin 2) : 0 ≤ center x.1 i ∧ center x.1 i ≤ 7 := by
      rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;> simp [center] <;> omega
    exact (basis_bound hp d x.2).trans (hentry hd).1
  obtain ⟨a,ha,hb,hz⟩ := Decic.weighted_dependence _ _ H hl hh hr M hM
  refine ⟨combine (indices k) a,combine_ne ha,combine_degree _,?_,?_⟩
  · intro d
    exact combine_bound20 hb (fun _ hd => (hentry hd).1.trans
      (Nat.pow_le_pow_right (by decide) (hentry hd).2)) hl.le d
  intro p hp e he
  rw [combine,map_sum,coeff_sum]
  refine Eq.trans (sum_congr rfl ?_) (hz ⟨p,e⟩ (mem_sigma.mpr ⟨hp,mem_jetIndices he⟩))
  intro d _
  have hC (z : ℤ) : shiftAt (center p) (C z) = C z := aeval_C _ _
  rw [map_mul,hC,coeff_C_mul]

private theorem absorb {a n k w g z : ℕ}
    (hn : a^500000000 ≤ n) (hw : w ≤ a^6000) (hz : z ≤ n^k)
    (hd : g ≤ w*z) : g^1000000 ≤ n^(1000000*k+12) := by
  have hw' : w^1000000 ≤ n^12 := by
    refine (Nat.pow_le_pow_left hw _).trans (le_trans ?_ (Nat.pow_le_pow_left hn 12))
    rw [← pow_mul, ← pow_mul]
  apply (Nat.pow_le_pow_left hd _).trans
  rw [mul_pow, Nat.mul_comm 1000000, pow_add, pow_mul, Nat.mul_comm]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left hz _) hw'

theorem root {n j k : ℕ} {S : Finset GridPt} {m : GridPt → ℕ}
    (hn : 2^500000000 ≤ n) (hj : 8 ≤ j) (hjn : j ≤ n)
    (hk : k ≤ 20) (hg : ∀ p ∈ S, p.1 < 8 ∧ p.2 < 8)
    (ht : (∑ p ∈ S, m p * (m p + 1) / 2) ≤ budget k)
    (hw : n^(1000000*k+12) < (∏ p ∈ S, Nat.gcd (n-p.1) (j-p.2) ^ m p)^1000000) :
    Root20 n j := by
  obtain ⟨F,hf,df,bf,hz⟩ := interpolate hk hg ht
  refine ⟨F,hf,df.trans hk,bf,?_⟩
  by_contra hne
  have hn8 := hj.trans hjn
  have hc : (indices k).card ≤ 2^8 := by
    rw [Multi.size, Multi.triangle]
    exact (Nat.div_le_div_right (Nat.mul_le_mul (Nat.add_le_add_right hk 1)
      (Nat.add_le_add_right hk 2))).trans (by decide)
  have hm : (∑ p ∈ S, m p) ≤ 231 := by
    refine le_trans (b:=∑ p ∈ S, m p * (m p + 1) / 2) (sum_le_sum ?_) ?_
    · intro p _
      rcases m p with _|w
      · decide
      rw [Nat.le_div_iff_mul_le (by decide)]
      exact Nat.mul_le_mul_left _ (by omega)
    · exact ht.trans ((Nat.sub_le _ _).trans (Nat.div_le_div_right
        (Nat.mul_le_mul (Nat.add_le_add_right hk 1) (Nat.add_le_add_right hk 2))))
  have hv := grid_value df bf hc ((show 0 < 8 by decide).trans_le hn8) hjn
  have hd := weighted_grid_overlap (m := m) hn8 hj hg (fun p hp =>
    eval_dvd_jet ((hg p hp).1.le.trans hn8) ((hg p hp).2.le.trans hj) (hz p hp))
  have hl : 420^(∑ p ∈ S, m p) * 2^(8+3825) ≤ 2^6000 := by
    refine (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 420 ≤ 2^9) _)).trans ?_
    rw [← pow_mul, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by clear * - hm; omega)
  apply hw.not_ge
  refine absorb hn hl (le_refl _) ?_
  rw [Nat.mul_assoc]
  exact (Nat.le_of_dvd (Nat.mul_pos (pow_pos (by decide) _) (Int.natAbs_pos.mpr hne)) hd).trans
    (Nat.mul_le_mul_left _ hv)

theorem equation_bound {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) (hne : ¬ Root20 n j)
    {k : ℕ} (hk : k ≤ 20) (m : GridPt → ℕ)
    (ht : (∑ p ∈ points n j, m p * (m p + 1) / 2) ≤ budget k) :
    (∑ p ∈ points n j, m p * TwentyThree.score n j p) ≤ 1000000*k+12 := by
  by_contra! h
  apply hne
  apply root (PeakBoundary.triple_large hij hj hbad hr) hij.le (by omega) hk
    (point_bounds hij hj hbad) ht
  refine (Nat.pow_lt_pow_right (by omega : 1 < n) h).trans_le ?_
  rw [← prod_pow_eq_pow_sum,← prod_pow]
  refine prod_le_prod fun p hp => ?_
  have hpos : 0 < Nat.gcd (n-p.1) (j-p.2) :=
    Nat.gcd_pos_of_pos_left _ (by have := (mem_points.mp hp).1; omega)
  rw [← pow_mul, Nat.mul_comm (m p) 1000000, pow_mul _ 1000000, Nat.mul_comm (m p), pow_mul]
  exact Nat.pow_le_pow_left (Nat.pow_log_le_self n (pow_pos hpos _).ne') _

end Erdos699.Peaks.Eight.Quint.TwentyFour
