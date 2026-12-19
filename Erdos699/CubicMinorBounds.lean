module

public import Erdos699.CubicDifference
public import Erdos699.CubicFifthDifference
public import Erdos699.CubicCover

/-!
# Two scales for the cubic row count

A group is an interval in the coordinate sqrt(2²⁰ A⁴ C). At its upper
end the fifth derivative is too small for the elementary error estimate.
The fourth divided difference forces sufficient spacing to recover
the missing factor in the fifth divided difference.
-/

@[expose] public section
namespace Erdos699I3.Fine

def box (A c : ℕ) : ℕ := Nat.sqrt (2^20 * A ^ 4 * c)

theorem large {A G N X C q : ℕ} (_ha : 1 ≤ A) (hn : N ≤ 4*A^21)
    (hg : 1024*A^5 ≤ G) (d : Cover.Data G N X C q) :
    2^20*C*A^15 < N ∧ 2^20*C < A^6 := by
  have h1 := Nat.mul_le_mul_left C (Nat.pow_le_pow_left hg 3)
  have h2 := d.size
  have h3 : 2^28*C*A^15 < N := by linarith only [h1,h2]
  refine ⟨by linarith only [h3,Nat.zero_le (C*A^15)],?_⟩
  apply Nat.lt_of_mul_lt_mul_right (a := A^15)
  linarith only [h3,hn,Nat.zero_le (A^21)]

theorem in_range {A C : ℕ} (ha : 1 ≤ A) (hc : 2^20*C < A^6) :
    box A C < A^5 := by
  apply Nat.sqrt_lt'.mpr
  calc
    _ = 2^20*C*A^4 := by ring
    _ < A^6*A^4 := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
    _ = _ := by ring

theorem lower_four {A C N : ℕ} (ha : 1 ≤ A)
    (hd : 2^20*C*A^15 < N) (hs : 2^20*C < A^6) :
    2^60*C^11 < (A^5)^6*N^2 := by
  apply Nat.lt_of_mul_lt_mul_right (a := A^30)
  calc
    _ ≤ (2^20*C)^9*(2^20*C*A^15)^2 := by
      linarith only [Nat.zero_le (C^11*A^30)]
    _ < (A^6)^9*N^2 := Nat.mul_lt_mul_of_le_of_lt
      (Nat.pow_le_pow_left hs.le 9) (Nat.pow_lt_pow_left hd (by decide)) (by positivity)
    _ = A^54*N^2 := by ring
    _ ≤ A^60*N^2 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right ha (by decide))
    _ = _ := by ring

private theorem width {A c d : ℕ} (ha : 1 ≤ A)
    (he : box A c = box A d) : 2^20*A^4*(d-c)^2 ≤ 4*c := by
  let D := 2^20*A^4
  have hD : 0 < D := by unfold D; positivity
  have ht : (D*c).sqrt = (D*d).sqrt := he
  have h1 := Nat.sqrt_le_add (D*d)
  rw [← ht] at h1
  have h2 := Nat.sqrt_le (D*c)
  have hu : D*(d-c) ≤ 2*(D*c).sqrt := by
    rw [Nat.mul_sub]
    omega
  apply Nat.le_of_mul_le_mul_left _ hD
  change D*(D*(d-c)^2) ≤ D*(4*c)
  calc
    _ = (D*(d-c))^2 := by ring
    _ ≤ (2*(D*c).sqrt)^2 := Nat.pow_le_pow_left hu 2
    _ ≤ D*(4*c) := by linarith only [Nat.sqrt_le' (D*c)]

theorem narrow {A c d : ℕ} (ha : 1 ≤ A) (he : box A c = box A d) :
    100*d ≤ 101*c := by
  have hw := width ha he
  have hq := Nat.mul_le_mul_right ((d-c)^2) (Nat.pow_le_pow_left ha 4)
  norm_num at hq
  have hw1 : 2^20 * (d-c)^2 ≤ 4*c := by linarith only [hw,hq]
  have h := Nat.le_self_pow (by decide : 2 ≠ 0) (d-c)
  omega

theorem upper_five {A N c d : ℕ} (ha : 1 ≤ A) (hn : N ≤ 4*A^21)
    (hc : 0 < c) (hs : 2^20*c < A^6) (he : box A c = box A d) :
    (d-c)^45*N^4 < c^22 := by
  have hw := width ha he
  have h1 := Nat.pow_le_pow_left hw 45
  have h2 := Nat.pow_le_pow_left hn 8
  have h3 : c ≤ A^6 := by omega
  apply (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp
  apply Nat.lt_of_mul_lt_mul_right (a := (2^20)^45*A^180)
  calc
    _ = (2^20*A^4*(d-c)^2)^45*N^8 := by ring
    _ ≤ (4*c)^45*(4*A^21)^8 := Nat.mul_le_mul h1 h2
    _ = (4^53*c^44*A^168)*c := by ring
    _ ≤ (4^53*c^44*A^168)*A^6 := Nat.mul_le_mul_left _ h3
    _ = 4^53*c^44*A^174 := by ring
    _ ≤ 4^53*c^44*A^180 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right ha (by decide))
    _ < _ := by linarith only [show 0 < c^44*A^180 by positivity]

private theorem lower_aux {A c N : ℕ} (ha : 1 ≤ A) (hd : 2^20*c*A^15 < N)
    (hs : 2^20*c < A^6) : 2^143*c^17 < A^60*N^2 := by
  apply Nat.lt_of_mul_lt_mul_right (a := A^30)
  calc
    _ ≤ (2^20*c)^15*(2^20*c*A^15)^2 := by
      linarith only [Nat.zero_le (c^17*A^30)]
    _ < (A^6)^15*N^2 := Nat.mul_lt_mul_of_le_of_lt
      (Nat.pow_le_pow_left hs.le 15) (Nat.pow_lt_pow_left hd (by decide)) (by positivity)
    _ = _ := by ring

theorem lower_five {A N c S : ℕ} (ha : 1 ≤ A) (hc : 0 < c)
    (hd : 2^20*c*A^15 < N) (hs : 2^20*c < A^6)
    (hgap : c^11 ≤ 2^15*S^30*N^2) :
    2^64*c^14 < (A^5)^6*S^15*N^2 := by
  have haux := lower_aux ha hd hs
  apply (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp
  apply Nat.lt_of_mul_lt_mul_left (a := 2^15)
  calc
    _ = 2^143*c^17*c^11 := by ring
    _ < A^60*N^2*c^11 := Nat.mul_lt_mul_of_pos_right haux (by positivity)
    _ ≤ A^60*N^2*(2^15*S^30*N^2) := Nat.mul_le_mul_left _ hgap
    _ = _ := by ring

theorem remainder {A G N X C q : ℕ} (hg : 1024*A^5 ≤ G) (d : Cover.Data G N X C q) :
    (A^5)^2*(4*X^3-C*N^2) ≤ 27*X^2 := by
  have h := Nat.pow_le_pow_left ((Nat.mul_le_mul_left q (by omega : A^5 ≤ G)).trans d.error.le) 2
  rw [d.eqn,Nat.add_sub_cancel_left]
  linarith only [h]

end Erdos699I3.Fine
