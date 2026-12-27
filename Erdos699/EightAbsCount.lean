module

public import Erdos699.EightAbsProfile
import all Erdos699.EightGrowth
public import Mathlib.Data.Finset.Sort
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Nat.Log

/-!
# Counting rows for one peak profile
-/

@[expose] public section
namespace Erdos699.Peaks.Eight
open Finset Nine

set_option maxHeartbeats 4000000
set_option exponentiation.threshold 1000000

/-- A chain of eight rows growing by a power of at least 101/43 spans
a power of at least 394 of its first row. -/
private theorem chain_large {s : Finset ℕ} (hs : 7 < s.card)
    (hp : ∀ n ∈ s, 1 < n)
    (hg : ∀ n ∈ s, ∀ m ∈ s, n < m → n^101 ≤ m^43) :
    ∃ n ∈ s, ∃ m ∈ s, n^394 ≤ m := by
  let f := s.orderEmbOfFin rfl
  let z : Fin s.card := ⟨0,by omega⟩
  have hf (i : Fin s.card) : f i ∈ s := s.orderEmbOfFin_mem rfl i
  have h (k : ℕ) (hk : k < s.card) : (f z)^(101^k) ≤ (f ⟨k,hk⟩)^(43^k) := by
    induction k with
    | zero => simp [z]
    | succ k ih =>
      have hlt : f ⟨k,by omega⟩ < f ⟨k+1,hk⟩ := f.strictMono (by exact Nat.lt_succ_self k)
      have ht := hg _ (hf _) _ (hf _) hlt
      rw [pow_succ 101 k, pow_mul, pow_succ 43 k, Nat.mul_comm (43^k), pow_mul]
      refine (Nat.pow_le_pow_left (ih (by omega)) 101).trans ?_
      rw [← pow_mul, Nat.mul_comm, pow_mul]
      exact Nat.pow_le_pow_left ht _
  refine ⟨f z,hf _,f ⟨7,hs⟩,hf _,?_⟩
  apply (Nat.pow_le_pow_iff_left (by decide : (43:ℕ)^7 ≠ 0)).mp
  rw [← pow_mul]
  exact (Nat.pow_le_pow_right (Nat.zero_lt_of_lt (hp _ (hf z)))
    (by decide : 394 * 43^7 ≤ 101^7)).trans (h 7 hs)

theorem paired_chains_small {s : Finset ℕ} (hp : ∀ n ∈ s, 1 < n)
    (hg : ∀ n ∈ s, ∀ m ∈ s, n < m → n^101 ≤ m^43)
    (hfar : ∀ n ∈ s, ∀ m ∈ s, ∀ r : ℕ, 397 ≤ r →
      n^(r-(3+min 1 (r/510))) ≤ m → m < n^(r-(2+min 1 (r/510))) → False) :
    s.card ≤ 7 := by
  by_contra! hs
  obtain ⟨n,hn,m,hm,h⟩ := chain_large hs hp hg
  have hb := hp n hn
  have hl := Nat.le_log_of_pow_le hb h
  let r := Nat.log n m + 3 + min 1 (Nat.log n m / 506)
  refine hfar n hn m hm r (by unfold r; omega) ?_ ?_
  · rw [show r-(3+min 1 (r/510)) = Nat.log n m by unfold r; omega]
    exact Nat.pow_log_le_self _ (Nat.ne_of_gt (Nat.zero_lt_of_lt (hp _ hm)))
  · rw [show r-(2+min 1 (r/510)) = Nat.log n m + 1 by unfold r; omega]
    exact Nat.lt_pow_succ_log_self hb m

/-- The same overlap that excludes distant rows enforces faster growth
within a class at short distances. -/
theorem growth_paired {n m j k : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hik : 8 < k) (hk : k ≤ m/2)
    (hbad' : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (m.choose 8) (m.choose k))
    (hlt : n < m) (heq : residues n 3 = residues m 3)
    (he : pairedProfile (levels n) = pairedProfile (levels m)) :
    n^101 ≤ m^43 := by
  have hu := paired_overlap (paired_bounds hij hj hbad) (paired_bounds hik hk hbad') he
  refine (growth_of_sum (U:=43) (V:=101) hij hj hbad hik hk hbad' hlt heq ?_).trans
    (Nat.pow_le_pow_left (Nat.sub_le m n) 43)
  have step (x y : ℕ) : 43 * min x y ≤ min (43*x) (101*y) :=
    le_min (Nat.mul_le_mul_left _ (min_le_left _ _))
      (Nat.mul_le_mul (by decide) (min_le_right _ _))
  have hs := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (step (levels n).a (levels m).a) (step (levels n).b (levels m).b))
    (step (levels n).c (levels m).c)) (step (levels n).d (levels m).d)
  refine lt_of_lt_of_le ?_ hs
  rw [← Nat.mul_add, ← Nat.mul_add, ← Nat.mul_add]
  exact lt_of_lt_of_le (by decide : 1000000 * 101 < 43 * 2350000) (Nat.mul_le_mul_left 43 hu)

end Erdos699.Peaks.Eight
