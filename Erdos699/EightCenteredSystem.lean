module

public import Erdos699.EightCenteredNorm
import all Erdos699.EightWeightedBox
import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! # A 3700-bit height bound with 135 conditions

Two quadratic blocks cost at most seven bits, since 11² ≤ 2⁷.
The 136 column costs sum to 2576, with another 8·135 bits for addition.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Centered
open MvPolynomial Finset

set_option Elab.async false
set_option exponentiation.threshold 5000
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000

def bits (i j : ℕ) := (7*(i/2+j/2)+1)/2 + 3*(i%2+j%2)

private theorem entries : ∀ i ∈ range 16, ∀ j ∈ range (16-i),
    cost i * cost j ≤ 2^(bits i j) ∧ bits i j ≤ 28 ∧ cost i * cost j ≤ 2^27 := by
  decide +kernel

private theorem entry {d : Exp2} (hd : d ∈ indices 15) :
    cost (d 0) * cost (d 1) ≤ 2^(bits (d 0) (d 1)) ∧
    bits (d 0) (d 1) ≤ 28 ∧ cost (d 0)*cost (d 1) ≤ 2^27 := by
  have := mem_indices.mp hd
  exact entries _ (mem_range.mpr (by omega)) _ (mem_range.mpr (by omega))

private theorem build {k r t : ℕ} (hk : k ≤ 15) (hr0 : 28 ≤ r)
    (room : (r + 8)*t < ∑ d ∈ indices k, (r - bits (d 0) (d 1)))
     {S : Finset GridPt} {m : GridPt → ℕ}
    (hg : ∀ p ∈ S, p.1 < 8 ∧ p.2 < 8)
    (ht : (∑ p ∈ S, m p * (m p + 1) / 2) ≤ t) :
    ∃ F : Biv, F ≠ 0 ∧ F.totalDegree ≤ k ∧ (∀ d, (F.coeff d).natAbs ≤ 2^(r+35)) ∧
      ∀ p ∈ S, ∀ d : Exp2, d 0 + d 1 < m p → (shiftAt (center p) F).coeff d = 0 := by
  let J := S.sigma fun p => jetIndices (m p)
  let H (d : Exp2) := bits (d 0) (d 1)
  have hl : (indices k).card < 2^8 := by
    rw [Multi.size,Multi.triangle]
    exact (Nat.div_le_div_right (Nat.mul_le_mul (Nat.add_le_add_right hk 1)
      (Nat.add_le_add_right hk 2))).trans_lt (by decide)
  let hentry := fun {d : Exp2} (hd : d ∈ indices k) => entry (d:=d)
    (mem_indices.mpr ((mem_indices.mp hd).trans hk))
  have hh (d : Exp2) (hd : d ∈ indices k) : H d ≤ r :=
    (hentry hd).2.1.trans hr0
  have hr : (r+8)*J.card < ∑ d ∈ indices k, (r-H d) := by
    simp only [J,card_sigma,jetIndices_card]
    exact (Nat.mul_le_mul_left _ ht).trans_lt room
  let M (d : Exp2) (x : Σ _p : GridPt, Exp2) := (shiftAt (center x.1) (basis d)).coeff x.2
  have hM (d) (hd : d ∈ indices k) (x) (hx : x ∈ J) : (M d x).natAbs ≤ 2^(H d) := by
    obtain ⟨hu,hv⟩ := hg x.1 (mem_sigma.mp hx).1
    have hp (i : Fin 2) : 0 ≤ center x.1 i ∧ center x.1 i ≤ 7 := by
      rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;> simp [center] <;> omega
    exact (basis_bound hp d x.2).trans (hentry hd).1
  obtain ⟨a,ha,hb,hz⟩ := Decic.weighted_dependence _ _ H hl hh hr M hM
  refine ⟨combine (indices k) a,combine_ne ha,combine_degree _,?_,?_⟩
  · intro d
    exact combine_bound hb (fun _ hd => (hentry hd).2.2) hl.le d
  intro p hp e he
  rw [combine,map_sum,coeff_sum]
  refine Eq.trans (sum_congr rfl ?_) (hz ⟨p,e⟩ (mem_sigma.mpr ⟨hp,mem_jetIndices he⟩))
  intro d _
  have hC (z : ℤ) : shiftAt (center p) (C z) = C z := aeval_C _ _
  rw [map_mul,hC,coeff_C_mul]

private theorem room15 : (3665 + 8)*135 < ∑ d ∈ indices 15, (3665 - bits (d 0) (d 1)) := by
  rw [indices,sum_image]
  · simp only [coords, sum_sigma,expPair_zero,expPair_one]
    decide +kernel
  rintro ⟨a,b⟩ _ ⟨c,d⟩ _ he
  have h0 := congrArg (fun e : Exp2 => e 0) he
  have h1 := congrArg (fun e : Exp2 => e 1) he
  simp at h0 h1
  subst c d
  rfl

theorem exists_fifteen {S : Finset GridPt} {m : GridPt → ℕ}
    (hg : ∀ p ∈ S, p.1 < 8 ∧ p.2 < 8)
    (ht : (∑ p ∈ S, m p * (m p + 1) / 2) ≤ 135) :
    ∃ F : Biv, F ≠ 0 ∧ F.totalDegree ≤ 15 ∧ (∀ d, (F.coeff d).natAbs ≤ 2^3700) ∧
      ∀ p ∈ S, ∀ d : Exp2, d 0 + d 1 < m p → (shiftAt (center p) F).coeff d = 0 := by
  exact build (k:=15) (r:=3665) (by decide) (by decide) room15 hg ht

private theorem room13 : (2665 + 8)*104 < ∑ d ∈ indices 13, (2665 - bits (d 0) (d 1)) := by
  rw [indices,sum_image]
  · simp only [coords, sum_sigma,expPair_zero,expPair_one]
    decide +kernel
  rintro ⟨a,b⟩ _ ⟨c,d⟩ _ he
  have h0 := congrArg (fun e : Exp2 => e 0) he
  have h1 := congrArg (fun e : Exp2 => e 1) he
  simp at h0 h1
  subst c d
  rfl

theorem exists_thirteen {S : Finset GridPt} {m : GridPt → ℕ}
    (hg : ∀ p ∈ S, p.1 < 8 ∧ p.2 < 8)
    (ht : (∑ p ∈ S, m p * (m p + 1) / 2) ≤ 104) :
    ∃ F : Biv, F ≠ 0 ∧ F.totalDegree ≤ 13 ∧ (∀ d, (F.coeff d).natAbs ≤ 2^2700) ∧
      ∀ p ∈ S, ∀ d : Exp2, d 0 + d 1 < m p → (shiftAt (center p) F).coeff d = 0 := by
  exact build (k:=13) (r:=2665) (by decide) (by decide) room13 hg ht

private theorem room12 : (2665 + 8)*90 < ∑ d ∈ indices 12, (2665 - bits (d 0) (d 1)) := by
  rw [indices,sum_image]
  · simp only [coords, sum_sigma,expPair_zero,expPair_one]
    decide +kernel
  rintro ⟨a,b⟩ _ ⟨c,d⟩ _ he
  have h0 := congrArg (fun e : Exp2 => e 0) he
  have h1 := congrArg (fun e : Exp2 => e 1) he
  simp at h0 h1
  subst c d
  rfl

theorem exists_twelve {S : Finset GridPt} {m : GridPt → ℕ}
    (hg : ∀ p ∈ S, p.1 < 8 ∧ p.2 < 8)
    (ht : (∑ p ∈ S, m p * (m p + 1) / 2) ≤ 90) :
    ∃ F : Biv, F ≠ 0 ∧ F.totalDegree ≤ 12 ∧ (∀ d, (F.coeff d).natAbs ≤ 2^2700) ∧
      ∀ p ∈ S, ∀ d : Exp2, d 0 + d 1 < m p → (shiftAt (center p) F).coeff d = 0 := by
  exact build (k:=12) (r:=2665) (by decide) (by decide) room12 hg ht

end Erdos699.Peaks.Eight.Quint.Centered
