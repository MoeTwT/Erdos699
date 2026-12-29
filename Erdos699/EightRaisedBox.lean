module

public import Erdos699.EightGeoSignedTwenty
import all Erdos699.EightWeightedBox
import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The first equation in degrees twenty-one through thirty-five

Use the centered basis in the first two degrees. From degree
twenty-three on the ordinary monomials already give enough room.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Raised
open MvPolynomial Finset Centered
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 20000
set_option exponentiation.threshold 1000000000

def budget (k : ℕ) := if k = 21 then 250 else 21*k-190

private theorem entries : ∀ i ∈ range 23, ∀ j ∈ range (23-i),
    cost i * cost j ≤ 2^(bits i j) ∧ bits i j ≤ 42 := by
  decide +kernel

private theorem entry {d : Exp2} (hd : d ∈ indices 22) :
    cost (d 0) * cost (d 1) ≤ 2^(bits (d 0) (d 1)) ∧ bits (d 0) (d 1) ≤ 42 := by
  have := mem_indices.mp hd
  exact entries _ (mem_range.mpr (by omega)) _ (mem_range.mpr (by omega))

private theorem all_rooms : ∀ k ∈ range 23, 21 ≤ k →
    (3689 + 9) * budget k < ∑ i ∈ range (k+1), ∑ j ∈ range (k+1-i), (3689 - bits i j) := by
  decide +kernel

private theorem room {k : ℕ} (hl : 21 ≤ k) (hk : k ≤ 22) :
    (3689 + 9) * budget k < ∑ d ∈ indices k, (3689 - bits (d 0) (d 1)) := by
  rw [indices,sum_image]
  · simp only [coords,sum_sigma,expPair_zero,expPair_one]
    exact all_rooms k (mem_range.mpr (by omega)) hl
  rintro ⟨a,b⟩ _ ⟨c,d⟩ _ he
  have h0 := congrArg (fun e : Exp2 => e 0) he
  have h1 := congrArg (fun e : Exp2 => e 1) he
  simp at h0 h1
  subst c d
  rfl

private theorem combine_bound22 {k R : ℕ} {a : Exp2 → ℤ}
    (ha : ∀ i ∈ indices k, (a i).natAbs ≤ 2^R)
    (hb : ∀ i ∈ indices k, cost (i 0)*cost (i 1) ≤ 2^42)
    (hc : (indices k).card ≤ 2^9) : bound (combine (indices k) a) (2^(R+51)) := by
  intro d
  rw [combine,coeff_sum]
  refine (Int.natAbs_sum_le _ _).trans ?_
  refine (sum_le_sum (g:=fun _ => 2^R*2^42) (fun i hi => ?_)).trans ?_
  · rw [coeff_C_mul,Int.natAbs_mul]
    exact Nat.mul_le_mul (ha _ hi) ((basic_bound _ _).trans (hb _ hi))
  rw [sum_const,smul_eq_mul]
  refine (Nat.mul_le_mul_right _ hc).trans_eq ?_
  rw [← pow_add,← pow_add,show 9+(R+42)=R+51 by omega]

theorem centered {k : ℕ} (hk0 : 21 ≤ k) (hk : k ≤ 22) {S : Finset GridPt} {m : GridPt → ℕ}
    (hg : ∀ p ∈ S, p.1 < 8 ∧ p.2 < 8)
    (ht : (∑ p ∈ S, m p * (m p + 1) / 2) ≤ budget k) :
    ∃ F : Biv, F ≠ 0 ∧ F.totalDegree ≤ k ∧ (∀ d, (F.coeff d).natAbs ≤ 2^3740) ∧
      ∀ p ∈ S, ∀ d : Exp2, d 0 + d 1 < m p → (shiftAt (center p) F).coeff d = 0 := by
  let J := S.sigma fun p => jetIndices (m p)
  let H (d : Exp2) := bits (d 0) (d 1)
  have hl : (indices k).card < 2^9 := by
    rw [Multi.size,Multi.triangle]
    exact (Nat.div_le_div_right (Nat.mul_le_mul (Nat.add_le_add_right hk 1)
      (Nat.add_le_add_right hk 2))).trans_lt (by decide)
  let hentry := fun {d : Exp2} (hd : d ∈ indices k) => entry (d:=d)
    (mem_indices.mpr ((mem_indices.mp hd).trans hk))
  have hh (d : Exp2) (hd : d ∈ indices k) : H d ≤ 3689 :=
    (hentry hd).2.trans (by decide)
  have hr : (3689+9)*J.card < ∑ d ∈ indices k, (3689-H d) := by
    simp only [J,card_sigma,jetIndices_card]
    exact (Nat.mul_le_mul_left _ ht).trans_lt (room hk0 hk)
  let M (d : Exp2) (x : Σ _p : GridPt, Exp2) := (shiftAt (center x.1) (Centered.basis d)).coeff x.2
  have hM (d) (hd : d ∈ indices k) (x) (hx : x ∈ J) : (M d x).natAbs ≤ 2^(H d) := by
    obtain ⟨hu,hv⟩ := hg x.1 (mem_sigma.mp hx).1
    have hp (i : Fin 2) : 0 ≤ center x.1 i ∧ center x.1 i ≤ 7 := by
      rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;> simp [center] <;> omega
    exact (basis_bound hp d x.2).trans (hentry hd).1
  obtain ⟨a,ha,hb,hz⟩ := Decic.weighted_dependence _ _ H hl hh hr M hM
  refine ⟨combine (indices k) a,combine_ne ha,combine_degree _,?_,?_⟩
  · intro d
    exact combine_bound22 hb (fun _ hd => (hentry hd).1.trans
      (Nat.pow_le_pow_right (by decide) (hentry hd).2)) hl.le d
  intro p hp e he
  rw [combine,map_sum,coeff_sum]
  refine Eq.trans (sum_congr rfl ?_) (hz ⟨p,e⟩ (mem_sigma.mpr ⟨hp,mem_jetIndices he⟩))
  intro d _
  have hC (z : ℤ) : shiftAt (center p) (C z) = C z := aeval_C _ _
  rw [map_mul,hC,coeff_C_mul]


theorem first_equation {k : ℕ} (hk : 21 ≤ k) (hu : k ≤ 35)
    {S : Finset GridPt} {m : GridPt → ℕ}
    (hg : ∀ p ∈ S, p.1 < 8 ∧ p.2 < 8)
    (ht : (∑ p ∈ S, m p * (m p + 1) / 2) ≤ budget k) :
    ∃ F : Biv, F ≠ 0 ∧ F.totalDegree ≤ k ∧ (∀ d, (F.coeff d).natAbs ≤ 2^3740) ∧
      ∀ p ∈ S, ∀ d : Exp2, d 0 + d 1 < m p → (shiftAt (center p) F).coeff d = 0 := by
  by_cases h : k ≤ 22
  · exact centered hk h hg ht
  have hc : Multi.triangle k < 2^10 :=
    (Nat.div_le_div_right (Nat.mul_le_mul (Nat.add_le_add_right hu 1)
      (Nat.add_le_add_right hu 2))).trans_lt (by decide : Multi.triangle 35 < 2^10)
  have hb := (by decide +kernel :
      ∀ q ∈ range 36, 23 ≤ q → (3740+3*q+10)*budget q < 3740*Multi.triangle q)
      k (mem_range.mpr (by omega)) (by omega)
  obtain ⟨F,hf,hd,bf,_,hz⟩ := weighted_exists_of_bits (T:=∅) (m:=m) (r:=3740) hc hg (by
    rw [card_empty,Nat.sub_zero]
    exact (Nat.mul_le_mul_left _ ht).trans_lt hb)
  exact ⟨F,hf,hd,bf,hz⟩

end Erdos699.Peaks.Eight.Quint.Raised
