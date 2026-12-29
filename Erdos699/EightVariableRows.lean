module

public import Erdos699.EightVariableColumns
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Adding contact and product estimates on disjoint rows -/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Geo.High.Coupled
open Finset MvPolynomial Slots Nine Solo ShortSpan Residual Quartic025 Conic025 ExtendedContact
set_option Elab.async false
set_option maxHeartbeats 2300000
set_option exponentiation.threshold 2000000000

structure Estimate (n j : ℕ) (μ k : GridPt → ℕ) (P : Finset GridPt)
    (r c w z : ℕ) : Prop where
  grid : ∀ p ∈ P, p.1 < 8 ∧ p.2 < 8
  room : ∀ p ∈ P, μ p ≤ k p
  rows : (∑ p ∈ P, Multi.triangle (k p)) = r
  cols : c ≤ ∑ p ∈ P, Multi.triangle (k p - μ p)
  weight : (∑ p ∈ P, (k p + 1)) = w
  power : n^z ≤ (∏ p ∈ P, Nat.gcd (n-p.1) (j-p.2) ^ (k p+1))^1000000

def productOn (n j t : ℕ) := ∏ s ∈ range (t+1), Nat.gcd (n-t) (j-s)

variable {n j t : ℕ} {μ k : GridPt → ℕ} {P Q : Finset GridPt}
    {r c w z r' c' w' z' : ℕ}

theorem Estimate.join (a : Estimate n j μ k P r c w z)
    (b : Estimate n j μ k Q r' c' w' z') (hd : Disjoint P Q) :
    Estimate n j μ k (P ∪ Q) (r+r') (c+c') (w+w') (z+z') where
  grid p hp := (mem_union.mp hp).elim (a.grid p) (b.grid p)
  room p hp := (mem_union.mp hp).elim (a.room p) (b.room p)
  rows := by rw [sum_union hd,a.rows,b.rows]
  cols := by rw [sum_union hd]; exact Nat.add_le_add a.cols b.cols
  weight := by rw [sum_union hd,a.weight,b.weight]
  power := by rw [prod_union hd,mul_pow,pow_add]; exact Nat.mul_le_mul a.power b.power

theorem separate {u : ℕ} (h : t ≠ u) : Disjoint (gridRow t) (gridRow u) := by
  apply disjoint_left.mpr
  intro p hp hq
  obtain ⟨i,_,rfl⟩ := mem_image.mp hp
  obtain ⟨s,_,he⟩ := mem_image.mp hq
  exact h (Prod.mk.inj he.symm).1

theorem row {S v : ℕ} (ht : t < 8) (hv : S ≤ v)
    (hm : sectionOrder μ t ≤ S) (hk : ∀ p ∈ gridRow t, k p = v)
    (hg : n^z ≤ (productOn n j t)^1000000) :
    Estimate n j μ k (gridRow t) ((t+1)*Multi.triangle v) (columns v (t+1) S)
      ((t+1)*(v+1)) (z*(v+1)) := by
  rw [← section_sum] at hm
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro p hp
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hp
    exact ⟨ht,(mem_range.mp hs).trans_le ht⟩
  · intro p hp
    rw [hk p hp]
    exact (single_le_sum (f:=μ) (fun _ _ => Nat.zero_le _) hp).trans (hm.trans hv)
  · rw [sum_congr rfl (g:=fun _ => Multi.triangle v) (fun p hp => by rw [hk p hp]),
      sum_const,smul_eq_mul,gridRow_size]
  · have hb := columns_le hv hm
    rw [gridRow_size] at hb
    exact hb.trans (sum_le_sum fun p hp => by rw [hk p hp])
  · rw [sum_congr rfl (g:=fun _ => v+1) (fun p hp => by rw [hk p hp]),
      sum_const,smul_eq_mul,gridRow_size]
  · rw [prod_congr rfl (g:=fun p => Nat.gcd (n-p.1) (j-p.2) ^ (v+1))
      (fun p hp => by rw [hk p hp]),prod_pow,gridRow,prod_image (fun _ _ _ _ h => (Prod.mk.inj h).2)]
    rw [pow_mul,pow_right_comm _ (v+1) 1000000]
    exact Nat.pow_le_pow_left hg _

end Erdos699.Peaks.Eight.Quint.Geo.High.Coupled
