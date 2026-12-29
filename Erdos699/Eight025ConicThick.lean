module

public import Erdos699.Eight025ConicRows


/-!
# At least two large grid divisors on every unoccupied row
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Conic025
open Finset

set_option Elab.async false
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1000000000

private theorem wide_gap {n g r k : ℕ} (hn : 0 < n)
    (hsize : 2^k ≤ n) (hr : r*1000000 ≤ k*230200) (h : g^1000000 < n^769800)
    (hng : n ≤ 2^r*g) : False := by
  have hc : (2^r)^1000000 ≤ n^230200 := by
    rw [← pow_mul]
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) hr).trans
      ((pow_mul 2 k 230200).le.trans (Nat.pow_le_pow_left hsize _))
  apply (lt_irrefl (n^1000000))
  calc
    _ ≤ (2^r*g)^1000000 := Nat.pow_le_pow_left hng _
    _ = (2^r)^1000000 * g^1000000 := mul_pow ..
    _ < n^230200 * n^769800 := (Nat.mul_le_mul_right _ hc).trans_lt
      (Nat.mul_lt_mul_of_pos_left h (pow_pos hn _))
    _ = _ := by rw [← pow_add]

private theorem many_small {n j t s : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (ht : t < 8) (hs : s ≤ t)
    (hd : n-t ∣ 420 * ∏ v ∈ range (t+1), Nat.gcd (n-t) (j-v))
    (hsmall : ∀ v : ℕ, v ≤ t → v ≠ s → Nat.gcd (n-t) (j-v) ≤ 2^2000) :
    n ≤ 2^16010 * Nat.gcd (n-t) (j-s) := by
  let S := (range (t+1)).erase s
  let g := fun v => Nat.gcd (n-t) (j-v)
  have hpos (v : ℕ) : 0 < g v := Nat.gcd_pos_of_pos_left _ (by omega)
  have hcard : S.card ≤ 8 := (card_le_card (erase_subset ..)).trans (by rw [card_range]; omega)
  have hprod : ∏ v ∈ S, g v ≤ 2^16000 := by
    calc
      _ ≤ ∏ _v ∈ S, (2:ℕ)^2000 := by
        apply prod_le_prod
        intro v hv
        obtain ⟨hne,hmem⟩ := mem_erase.mp hv
        exact hsmall v (Nat.le_of_lt_succ (mem_range.mp hmem)) hne
      _ = (2^2000)^S.card := prod_const ..
      _ ≤ (2^2000)^8 := Nat.pow_le_pow_right (by decide) hcard
      _ = _ := by rw [← pow_mul]
  change n-t ∣ 420 * ∏ v ∈ range (t+1), g v at hd
  rw [← mul_prod_erase _ _ (mem_range.mpr (Nat.lt_succ_of_le hs))] at hd
  have h : n-t ≤ 420 * (g s * 2^16000) := by
    have hp : 0 < ∏ v ∈ S, g v := prod_pos fun v _ ↦ hpos v
    exact (Nat.le_of_dvd (Nat.mul_pos (by decide) (Nat.mul_pos (hpos s) hp)) hd).trans
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hprod))
  change n ≤ 2^16010 * g s
  have hn : n ≤ 2 * (n-t) := by omega
  refine hn.trans ((Nat.mul_le_mul_left _ h).trans ?_)
  rw [← Nat.mul_assoc, Nat.mul_comm (g s), ← Nat.mul_assoc]
  apply Nat.mul_le_mul_right
  rw [show 16010 = 10+16000 by decide, pow_add]
  exact Nat.mul_le_mul_right _ (by decide)

theorem thick_other {n j t s : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ q : ℕ, q.Prime ∧ 8 ≤ q ∧ q ∣ Nat.gcd (n.choose 8) (n.choose j))
    (ht : t < 8) (hf : t ∉ ({n % 8, n % 27, n % 125, n % 343} : Finset ℕ))
    (hs : s ≤ t) : ∃ v : ℕ, v ≤ t ∧ v ≠ s ∧ 2^2000 < Nat.gcd (n-t) (j-v) := by
  by_contra! hsmall
  have hd : n-t ∣ 420 * ∏ v ∈ range (t+1), Nat.gcd (n-t) (j-v) := by
    apply row_pay hij hj hbad ht hf
    intro _ _ v hv _
    exact dvd_prod_of_mem _ (mem_range.mpr (Nat.lt_succ_of_le hv))
  exact wide_gap (by omega) (large hij hj hbad) (by decide : 16010*1000000 ≤ 100000000*230200)
    (slot_gcd_lt hij hj hbad ht hs) (many_small hij hj ht hs hd hsmall)

end Erdos699.Peaks.Eight.Conic025
