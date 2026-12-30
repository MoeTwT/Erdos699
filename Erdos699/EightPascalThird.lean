module

public import Erdos699.EightPascalTransfer

/-! # Third minors of primitive Pascal rows

For three arbitrary columns, the alternating sum of the six products,
scaled by the reduced row denominators, is the Vandermonde product
times the three primitive entries. The resulting divisibility uses
two successive rows simultaneously.
-/

@[expose] public section
namespace Erdos699.PascalBlock
open Peaks.Eight.Residual
set_option Elab.async false
set_option maxHeartbeats 2400000

def thirdTerm (n i j k a b c : ℕ) : ℕ :=
  prim n i j (k+2) (a+2) * prim n i j (k+1) (b+1) * prim n i j k c

variable {n i j k a b c : ℕ} (hij : i ≤ j) (hj : j ≤ n/2)
include hij hj

private theorem third_scale (hk : k+1 < i) (ha : a ≤ k) (hb : b ≤ k) (c : ℕ) :
    common n j k ^ 2 * common n j (k+1) * thirdTerm n i j k a b c =
    (j-(a+1)) * (j-a) * (j-b) * prim n i j k a * prim n i j k b * prim n i j k c := by
  have ht : k < i := by omega
  calc
    _ = (common n j k * (common n j (k+1) * prim n i j (k+2) (a+2))) *
        (common n j k * prim n i j (k+1) (b+1)) * prim n i j k c := by
          unfold thirdTerm
          ring
    _ = _ := by
      rw [primitive_transfer hij hj hk (Nat.succ_le_succ ha), Nat.mul_left_comm (common n j k),
        primitive_transfer hij hj ht ha, primitive_transfer hij hj ht hb]
      ring

theorem third_minor (hk : k+1 < i) (hab : a < b) (hbc : b < c) (hc : c ≤ k) :
    (common n j k ^ 2 * common n j (k+1)) *
      (thirdTerm n i j k a b c + thirdTerm n i j k b c a + thirdTerm n i j k c a b) =
    (common n j k ^ 2 * common n j (k+1)) *
      (thirdTerm n i j k a c b + thirdTerm n i j k c b a + thirdTerm n i j k b a c) +
      (b-a) * (c-a) * (c-b) * prim n i j k a * prim n i j k b * prim n i j k c := by
  have hb := hbc.le.trans hc
  have ha := hab.le.trans hb
  let T := common n j k ^ 2 * common n j (k+1)
  rw [Nat.mul_add T, Nat.mul_add T, Nat.mul_add T, Nat.mul_add T,
    third_scale hij hj hk ha hb c, third_scale hij hj hk hb hc a, third_scale hij hj hk hc ha b,
    third_scale hij hj hk ha hc b, third_scale hij hj hk hc hb a, third_scale hij hj hk hb ha c]
  rw [show j-(a+1) = j-(c+1)+(c-b)+(b-a) by omega, show j-a = j-(c+1)+(c-b)+(b-a)+1 by omega,
    show j-(b+1) = j-(c+1)+(c-b) by omega, show j-b = j-(c+1)+(c-b)+1 by omega,
    show j-c = j-(c+1)+1 by omega, show c-a = (c-b)+(b-a) by omega]
  ring

theorem third_minor_dvd (hk : k+1 < i) (hab : a < b) (hbc : b < c) (hc : c ≤ k) :
    common n j k ^ 2 * common n j (k+1) ∣
      (b-a) * (c-a) * (c-b) * prim n i j k a * prim n i j k b * prim n i j k c := by
  apply (Nat.dvd_add_iff_right (dvd_mul_right (common n j k ^ 2 * common n j (k+1))
    (thirdTerm n i j k a c b + thirdTerm n i j k c b a + thirdTerm n i j k b a c))).mpr
  rw [← third_minor hij hj hk hab hbc hc]
  exact dvd_mul_right _ _

end Erdos699.PascalBlock
