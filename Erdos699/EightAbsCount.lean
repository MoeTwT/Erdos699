module

public import Erdos699.EightGrowth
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

/-- A chain of thirty rows growing by a power of at least 3/2 spans
a power of at least 100000 of its first row. -/
private theorem chain_large {s : Finset ℕ} (hs : 29 < s.card)
    (hp : ∀ n ∈ s, 1 < n)
    (hg : ∀ n ∈ s, ∀ m ∈ s, n < m → n^3 ≤ m^2) :
    ∃ n ∈ s, ∃ m ∈ s, n^100000 ≤ m := by
  let f := s.orderEmbOfFin rfl
  let z : Fin s.card := ⟨0,by omega⟩
  have hf (i : Fin s.card) : f i ∈ s := s.orderEmbOfFin_mem rfl i
  have h (k : ℕ) (hk : k < s.card) : (f z)^(3^k) ≤ (f ⟨k,hk⟩)^(2^k) := by
    induction k with
    | zero => simp [z]
    | succ k ih =>
      have hlt : f ⟨k,by omega⟩ < f ⟨k+1,hk⟩ := f.strictMono (by exact Nat.lt_succ_self k)
      have ht := hg _ (hf _) _ (hf _) hlt
      rw [pow_succ 3 k, pow_mul, pow_succ 2 k, Nat.mul_comm (2^k), pow_mul]
      refine (Nat.pow_le_pow_left (ih (by omega)) 3).trans ?_
      rw [← pow_mul, Nat.mul_comm, pow_mul]
      exact Nat.pow_le_pow_left ht _
  refine ⟨f z,hf _,f ⟨29,hs⟩,hf _,?_⟩
  apply (Nat.pow_le_pow_iff_left (by decide : (2:ℕ)^29 ≠ 0)).mp
  rw [← pow_mul]
  exact (Nat.pow_le_pow_right (Nat.zero_lt_of_lt (hp _ (hf z)))
    (by decide : 100000 * 2^29 ≤ 3^29)).trans (h 29 hs)

theorem chains_small {s : Finset ℕ} (hp : ∀ n ∈ s, 1 < n)
    (hg : ∀ n ∈ s, ∀ m ∈ s, n < m → n^3 ≤ m^2)
    (hfar : ∀ n ∈ s, ∀ m ∈ s, ∀ r : ℕ, 1000 ≤ r →
      n^(100*r) ≤ m → m < n^(100*(r+1)) → False) :
    s.card ≤ 29 := by
  by_contra! hs
  obtain ⟨n,hn,m,hm,h⟩ := chain_large hs hp hg
  have hb : 1 < n^100 := Nat.one_lt_pow (by decide) (hp n hn)
  have hle : (n^100)^1000 ≤ m := by rw [← pow_mul]; exact h
  let r := Nat.log (n^100) m
  refine hfar n hn m hm r (Nat.le_log_of_pow_le hb hle) ?_ ?_
  · rw [pow_mul]
    exact Nat.pow_log_le_self _ (Nat.ne_of_gt (Nat.zero_lt_of_lt (hp _ hm)))
  · rw [pow_mul]
    exact Nat.lt_pow_succ_log_self hb m

/-- The fourth coordinate need not be binned. Use the sum bound on the
row with the smaller fourth coordinate. -/
def profile (x : Quad) : ℕ × ℕ × ℕ := (x.a/13529,x.b/13529,x.c/13529)

theorem overlap_of_profile {x y : Quad}
    (hx : 2470584 ≤ x.sum) (hy : 2470584 ≤ y.sum) (he : profile x = profile y) :
    2430000 ≤ min x.a y.a + min x.b y.b + min x.c y.c + min x.d y.d := by
  simp only [Quad.sum, profile, Prod.mk.injEq] at hx hy he
  omega

theorem profile_mem {n : ℕ} (hn : 9 ≤ n) :
    profile (levels n) ∈ range 74 ×ˢ range 74 ×ˢ range 74 := by
  have hx := levels_max hn
  simp only [Quad.LE] at hx
  simp only [profile, mem_product, mem_range]
  omega

end Erdos699.Peaks.Eight
