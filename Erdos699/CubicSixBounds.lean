module

public import Erdos699.CubicDifference
public import Erdos699.CubicFifthDifference
public import Erdos699.CubicCover

/-!
# Two scales for the cubic row count

A group is an interval in the coordinate sqrt(64 A⁹ C). At its upper
end the fifth derivative is too small for the elementary error estimate.
The fourth divided difference forces sufficient spacing to recover
the missing factor in the fifth divided difference.
-/

@[expose] public section
namespace Erdos699I3.Sparse

def box (A c : ℕ) : ℕ := Nat.sqrt (64 * A ^ 9 * c)

theorem large {A G N X C q : ℕ} (_ha : 1 ≤ A) (hn : N ≤ 4*A^46)
    (hg : 64*A^11 ≤ G) (d : Cover.Data G N X C q) :
    4096*C*A^33 < N ∧ 4096*C < A^13 := by
  have h1 := Nat.mul_le_mul_left C (Nat.pow_le_pow_left hg 3)
  have h2 := d.size
  have h3 : 65536*C*A^33 < N := by linarith only [h1,h2]
  refine ⟨by linarith only [h3,Nat.zero_le (C*A^33)],?_⟩
  apply Nat.lt_of_mul_lt_mul_right (a := A^33)
  linarith only [h3,hn,Nat.zero_le (A^46)]

theorem in_range {A C : ℕ} (ha : 1 ≤ A) (hc : 4096*C < A^13) :
    box A C < A^11 := by
  apply Nat.sqrt_lt'.mpr
  calc
    _ = 64*C*A^9 := by ring
    _ < A^13*A^9 := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
    _ = _ := by ring

theorem lower_four {A C N : ℕ} (ha : 1 ≤ A)
    (hd : 4096*C*A^33 < N) (hs : 4096*C < A^13) :
    2^60*C^11 < (A^11)^6*N^2 := by
  apply Nat.lt_of_mul_lt_mul_right (a := A^66)
  calc
    _ ≤ (4096*C)^9*(4096*C*A^33)^2 := by
      linarith only [Nat.zero_le (C^11*A^66)]
    _ < (A^13)^9*N^2 := Nat.mul_lt_mul_of_le_of_lt
      (Nat.pow_le_pow_left hs.le 9) (Nat.pow_lt_pow_left hd (by decide)) (by positivity)
    _ = A^117*N^2 := by ring
    _ ≤ A^132*N^2 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right ha (by decide))
    _ = _ := by ring

private theorem width {A c d : ℕ} (ha : 1 ≤ A)
    (he : box A c = box A d) : 64*A^9*(d-c)^2 ≤ 4*c := by
  let D := 64*A^9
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

theorem upper_five {A N c d : ℕ} (ha : 1 ≤ A) (hn : N ≤ 4*A^46)
    (hc : 0 < c) (hs : 4096*c < A^13) (he : box A c = box A d) :
    2^18*(d-c)^45*N^2 < c^14 := by
  have hw := width ha he
  have h1 := Nat.pow_le_pow_left hw 45
  have h2 := Nat.pow_le_pow_left hn 4
  have h3 := Nat.pow_le_pow_left (by omega : c ≤ A^13) 17
  apply (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp
  apply Nat.lt_of_mul_lt_mul_right (a := 64^45*A^405)
  calc
    _ = 2^36*((64*A^9*(d-c)^2)^45*N^4) := by ring
    _ ≤ 2^36*((4*c)^45*(4*A^46)^4) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul h1 h2)
    _ = (2^36*4^49*c^28*A^184)*c^17 := by ring
    _ ≤ (2^36*4^49*c^28*A^184)*(A^13)^17 :=
      Nat.mul_le_mul_left _ h3
    _ < _ := by linarith only [show 0 < c^28*A^405 by positivity]

private theorem lower_aux {A d N : ℕ} (ha : 1 ≤ A) (hd : 4096*d*A^33 < N)
    (hs : 4096*d < A^13) : 2^146*d^17 < A^132*N^2 := by
  apply Nat.lt_of_mul_lt_mul_right (a := A^66)
  calc
    _ ≤ (4096*d)^15*(4096*d*A^33)^2 := by
      linarith only [Nat.zero_le (d^17*A^66)]
    _ < (A^13)^15*N^2 := Nat.mul_lt_mul_of_le_of_lt
      (Nat.pow_le_pow_left hs.le 15) (Nat.pow_lt_pow_left hd (by decide)) (by positivity)
    _ = A^195*N^2 := by ring
    _ ≤ A^198*N^2 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right ha (by decide))
    _ = _ := by ring

theorem lower_five {A N c d S : ℕ} (ha : 1 ≤ A) (hc : 0 < c)
    (hd : 4096*d*A^33 < N) (hs : 4096*d < A^13) (he : box A c = box A d)
    (hgap : c^11 ≤ 2^15*S^30*N^2) :
    2^60*d^14 < (A^11)^6*S^15*N^2 := by
  have hw := width ha he
  have hdc : d ≤ 2*c := by
    have hq := Nat.mul_le_mul_right ((d-c)^2) (Nat.pow_le_pow_left ha 9)
    norm_num at hq
    have hw1 : 64 * (d-c)^2 ≤ 4*c := by linarith only [hw,hq]
    have h := Nat.le_self_pow (by decide : 2 ≠ 0) (d-c)
    omega
  have haux := lower_aux ha hd hs
  have h1 : 2^135*d^28 < A^132*N^2*c^11 := by
    calc
      _ = 2^135*d^17*d^11 := by ring
      _ ≤ 2^135*d^17*(2*c)^11 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hdc _)
      _ = 2^146*d^17*c^11 := by ring
      _ < _ := Nat.mul_lt_mul_of_pos_right haux (by positivity)
  apply (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp
  apply Nat.lt_of_mul_lt_mul_left (a := 2^15)
  calc
    _ = 2^135*d^28 := by ring
    _ < A^132*N^2*c^11 := h1
    _ ≤ A^132*N^2*(2^15*S^30*N^2) := Nat.mul_le_mul_left _ hgap
    _ = _ := by ring

theorem remainder {A G N X C q : ℕ} (hg : 64*A^11 ≤ G) (d : Cover.Data G N X C q) :
    (A^11)^2*(4*X^3-C*N^2) ≤ 27*X^2 := by
  have h := Nat.pow_le_pow_left ((Nat.mul_le_mul_left q (by omega : A^11 ≤ G)).trans d.error.le) 2
  rw [d.eqn,Nat.add_sub_cancel_left]
  linarith only [h]

end Erdos699I3.Sparse
