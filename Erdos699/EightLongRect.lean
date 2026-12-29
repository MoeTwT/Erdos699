module

public import Erdos699.EightDoubleRect

/-!
# Rectangular support for contact with curves of degree up to fifteen

For k = deg_Y A, take 1000 layers of multiples of A and k layers of
multiples of G. The second multiplier then has Y-degree below k unless
it is zero. The long X direction leaves enough room for an additional
block of pure powers of X, even with the larger height of G.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.LongContact
open Finset MvPolynomial
open Decic (rect rect_card mem_rect)

set_option Elab.async false
set_option maxRecDepth 4000
set_option exponentiation.threshold 32000000
set_option maxHeartbeats 1500000

opaque widthCount : {w : ℕ // w = 1000000000} := ⟨1000000000, rfl⟩

def width : ℕ := widthCount.val

theorem width_eq : width = 1000000000 := widthCount.property

def basis (k : ℕ) : Finset Index :=
  ((rect width 1000).disjSum (rect width k)).disjSum (range width)

def height : Index → ℕ
  | .inl (.inl _) => 4000
  | .inl (.inr _) => 32000000
  | .inr _ => 0

theorem count {k : ℕ} (hk : k ≤ 15) : (basis k).card < 2^40 := by
  rw [basis, card_disjSum, card_disjSum, rect_card, rect_card, card_range, width_eq]
  omega

theorem bits {k : ℕ} (hk : k ≤ 15) :
    (495000000 + 40) * (rect (width + 1000) (1000+k)).card < ∑ i ∈ basis k, (495000000 - height i) := by
  simp only [basis, sum_disjSum, height, sum_const, nsmul_eq_mul, Nat.cast_id, rect_card, card_range, width_eq]
  omega

theorem height_le (i : Index) : height i ≤ 495000000 := by
  rcases i with (e|e)|i <;> simp [height]

theorem column_height {A G : Biv} (ba : ∀ d, (A.coeff d).natAbs ≤ 2^4000)
    (bg : ∀ d, (G.coeff d).natAbs ≤ 2^32000000) (i : Index) (d : Exp2) :
    ((column A G i).coeff d).natAbs ≤ 2^(height i) := by
  have bound {P : Biv} {h : ℕ} (hp : ∀ e, (P.coeff e).natAbs ≤ 2^h) (e : Exp2) :
      ((monomial e 1 * P).coeff d).natAbs ≤ 2^h := by
    rw [coeff_monomial_mul']
    split
    · rw [one_mul]; exact hp _
    exact Nat.zero_le _
  rcases i with (e|e)|i
  · rw [height]; exact bound ba e
  · rw [height]; exact bound bg e
  rw [column, X_pow_eq_monomial, coeff_monomial, height, pow_zero]
  split <;> simp

private theorem mul_rect {P : Biv} {e : Exp2} {b c : ℕ}
    (hx : P.degreeOf 0 ≤ 1000) (hy : P.degreeOf 1 ≤ c) (he : e ∈ rect width b) :
    (monomial e 1 * P).support ⊆ rect (width + 1000) (b + c) := by
  intro d hd
  have h0 := (monomial_le_degreeOf 0 hd).trans (degreeOf_mul_le ..)
  have h1 := (monomial_le_degreeOf 1 hd).trans (degreeOf_mul_le ..)
  rw [degreeOf_monomial_eq _ _ one_ne_zero] at h0 h1
  rw [mem_rect] at he ⊢
  omega

theorem column_rect {A G : Biv} (da : A.totalDegree ≤ 15) (dg : G.totalDegree ≤ 1000)
    (i : Index) (hi : i ∈ basis (A.degreeOf 1)) :
    (column A G i).support ⊆ rect (width + 1000) (1000 + A.degreeOf 1) := by
  rcases i with (e|e)|i
  · exact mul_rect ((degreeOf_le_totalDegree A 0).trans (da.trans (by decide))) le_rfl
      (by simpa [basis] using hi)
  · rw [Nat.add_comm 1000]
    exact mul_rect ((degreeOf_le_totalDegree G 0).trans dg)
      ((degreeOf_le_totalDegree G 1).trans dg) (by simpa [basis] using hi)
  · have hi' : i < width := by simpa [basis] using hi
    intro d hd
    rw [column, X_pow_eq_monomial, mem_support_iff, coeff_monomial] at hd
    have he : d = Finsupp.single (0 : Fin 2) i := by
      by_contra hn
      exact hd (ite_eq_right hn)
    subst d
    rw [mem_rect, Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0)]
    omega

end Erdos699.Peaks.Eight.Quint.LongContact
