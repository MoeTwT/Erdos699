module

public import Erdos699.EightDoubleWeighted
public import Erdos699.EightDoubleHeight

/-!
# Rectangular support for elimination in Y

For k = deg_Y A, take 59 layers of multiples of A and k layers of
multiples of G. The second multiplier then has Y-degree below k unless
it is zero. The long X direction leaves enough room for an additional
block of pure powers of X, even with the larger height of G.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Decic
open Finset MvPolynomial

set_option Elab.async false
set_option maxRecDepth 4000
set_option exponentiation.threshold 8000000
set_option maxHeartbeats 1500000

@[irreducible] def rect (w h : ℕ) : Finset Exp2 :=
  (range w ×ˢ range h).image fun p => expPair p.1 p.2

theorem rect_card (w h : ℕ) : (rect w h).card = w * h := by
  rw [rect, card_image_of_injective, card_product, card_range, card_range]
  rintro ⟨a,b⟩ ⟨c,d⟩ he
  have h0 := congrArg (fun e : Exp2 => e 0) he
  have h1 := congrArg (fun e : Exp2 => e 1) he
  simp at h0 h1
  subst c d
  rfl

theorem mem_rect {e : Exp2} {w h : ℕ} : e ∈ rect w h ↔ e 0 < w ∧ e 1 < h := by
  unfold rect
  constructor
  · intro he
    obtain ⟨⟨a,b⟩, hm, rfl⟩ := mem_image.mp he
    simpa using hm
  intro he
  refine mem_image.mpr ⟨(e 0, e 1), by simpa using he, ?_⟩
  ext i
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> simp

opaque widthCount : {w : ℕ // w = 100000} := ⟨100000, rfl⟩

def width : ℕ := widthCount.val

theorem width_eq : width = 100000 := widthCount.property

def basis (k : ℕ) : Finset Index :=
  ((rect width 59).disjSum (rect width k)).disjSum (range width)

def height : Index → ℕ
  | .inl (.inl _) => 4000
  | .inl (.inr _) => 8000000
  | .inr _ => 0

theorem count {k : ℕ} (hk : k ≤ 10) : (basis k).card < 2^23 := by
  rw [basis, card_disjSum, card_disjSum, rect_card, rect_card, card_range, width_eq]
  omega

theorem bits {k : ℕ} (hk : k ≤ 10) :
    (95000000 + 23) * (rect (width + 59) (59+k)).card < ∑ i ∈ basis k, (95000000 - height i) := by
  simp only [basis, sum_disjSum, height, sum_const, nsmul_eq_mul, Nat.cast_id, rect_card, card_range, width_eq]
  omega

theorem height_le (i : Index) : height i ≤ 95000000 := by
  rcases i with (e|e)|i <;> simp [height]

theorem column_height {A G : Biv} (ba : ∀ d, (A.coeff d).natAbs ≤ 2^4000)
    (bg : ∀ d, (G.coeff d).natAbs ≤ 2^8000000) (i : Index) (d : Exp2) :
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
    (hx : P.degreeOf 0 ≤ 59) (hy : P.degreeOf 1 ≤ c) (he : e ∈ rect width b) :
    (monomial e 1 * P).support ⊆ rect (width + 59) (b + c) := by
  intro d hd
  have h0 := (monomial_le_degreeOf 0 hd).trans (degreeOf_mul_le ..)
  have h1 := (monomial_le_degreeOf 1 hd).trans (degreeOf_mul_le ..)
  rw [degreeOf_monomial_eq _ _ one_ne_zero] at h0 h1
  rw [mem_rect] at he ⊢
  omega

theorem column_rect {A G : Biv} (da : A.totalDegree ≤ 10) (dg : G.totalDegree ≤ 59)
    (i : Index) (hi : i ∈ basis (A.degreeOf 1)) :
    (column A G i).support ⊆ rect (width + 59) (59 + A.degreeOf 1) := by
  rcases i with (e|e)|i
  · exact mul_rect ((degreeOf_le_totalDegree A 0).trans (da.trans (by decide))) le_rfl
      (by simpa [basis] using hi)
  · rw [Nat.add_comm 59]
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

end Erdos699.Peaks.Eight.Quint.Decic
