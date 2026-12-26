module

public import Erdos699.EightLayout

/-!
# Weighted comparison with two distinguished primes

For four distinct positions {0,1,4,t} the multiplicities at 0 and 1
may each be as large as 5k while the other two are at most 3k.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight
open Slots Finset Nine

set_option maxHeartbeats 3000000
set_option exponentiation.threshold 1000000000

theorem double_upper {n j t k : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    {pos m : ℕ → ℕ} (ht : ∀ p, pos p < 8) (hd : ∀ p, top n 8 p ∣ n-pos p)
    (hi : Set.InjOn pos (indices 8)) (he : (indices 8).image pos = {0,1,4,t})
    (hjnt : ∀ p ∈ indices 8, ∀ q ∈ indices 8, p ≠ q →
      3*(levels n).sum + 2*(low 9 1000000 n p + low 9 1000000 n q) ≤ 12272902)
    (h0 : m 0 ≤ 5*k) (h1 : m 1 ≤ 5*k) (h4 : m 4 ≤ 3*k) (ht' : m t ≤ 3*k) :
    ((Quad.pack pos).map m).dot (levels n) + ((Quad.pack pos).map m).sum ≤
      k*12272902 + 20*k := by
  obtain ⟨p,hp,hp'⟩ := zero_occupied hij hj hbad ht hd
  obtain ⟨q,hq,hq'⟩ := one_occupied hij hj hbad ht hd
  have hpq : p ≠ q := by rintro rfl; omega
  have hJ := Nat.mul_le_mul_left k (hjnt p hp q hq hpq)
  have hw (r : ℕ) (hr : r ∈ indices 8) :
      m (pos r) ≤ 3*k + (if r = p then 2*k else 0) + (if r = q then 2*k else 0) ∧
      m (pos r) ≤ 5*k := by
    have hr' := mem_image_of_mem pos hr
    rw [he] at hr'
    simp only [mem_insert, mem_singleton] at hr'
    rcases hr' with h | h | h | h
    · have e : r = p := hi hr hp (h.trans hp'.symm)
      rw [h, ite_eq_left e]
      omega
    · have e : r = q := hi hr hq (h.trans hq'.symm)
      rw [h, ite_eq_left e]
      omega
    · rw [h]; omega
    · rw [h]; omega
  have hm : ((Quad.pack pos).map m).sum ≤ 20*k := by
    have h2 := (hw 2 (by decide)).2
    have h3 := (hw 3 (by decide)).2
    have h5 := (hw 5 (by decide)).2
    have h7 := (hw 7 (by decide)).2
    simp only [Quad.pack, Quad.map, Quad.sum]
    omega
  apply Nat.add_le_add _ hm
  refine le_trans ?_ hJ
  let L := low 9 1000000 n
  have heq : indices 9 = indices 8 := by decide +kernel
  have hs : (levels n).sum = ∑ r ∈ indices 8, L r := by
    rw [show indices 8 = {2,3,5,7} by decide +kernel]
    simp [L, levels, Quad.pack, Quad.sum, Nat.add_assoc]
  change (Quad.pack (fun r => m (pos r))).dot (Quad.pack L) ≤ _
  rw [← Quad.pack_dot, heq, hs]
  calc
    _ ≤ ∑ r ∈ indices 8, (3*k + (if r = p then 2*k else 0) +
          (if r = q then 2*k else 0))*L r := by
        exact sum_le_sum (fun r hr => Nat.mul_le_mul_right _ (hw r hr).1)
    _ = _ := by
        simp only [Nat.add_mul, ite_mul, zero_mul, sum_add_distrib,
          sum_ite_eq', ite_eq_left hp, ite_eq_left hq, ← mul_sum]
        change 3*k*(∑ r ∈ indices 8, L r) + 2*k*L p + 2*k*L q =
          k*(3*(∑ r ∈ indices 8, L r) + 2*(L p + L q))
        ring

end Erdos699.Peaks.Eight
