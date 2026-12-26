module

public import Erdos699.NineWeight
public import Erdos699.NinePoly6N0
public import Erdos699.NinePoly14N1
public import Erdos699.NinePoly81N2

/-!
# Three occupied positions in column nine under a total level bound

The scale is one million. We group primes by their actual positions,
so the bounds still apply when several peaks divide the same term.
-/

@[expose] public section
namespace Erdos699.Peaks.Nine
open Finset Slots

set_option exponentiation.threshold 1000000000

def loadAt (n : ℕ) (pos : ℕ → ℕ) (s : ℕ) : ℕ :=
  ∑ p ∈ (indices 9).filter (fun p => pos p = s), low 9 1000000 n p

theorem load_lt {n : ℕ} {pos : ℕ → ℕ} (hn : 9 ≤ n)
    (hd : ∀ p, top n 9 p ∣ n-pos p) {s : ℕ} (hs : s < 9) :
    loadAt n pos s < 1000000 := by
  unfold loadAt
  apply collision_low (lt_of_lt_of_le hs hn) (by decide)
  · intro p hp
    exact (mem_filter.mp (mem_filter.mp hp).1).2
  · intro p hp
    simpa only [(mem_filter.mp hp).2] using hd p

private theorem sum_eq (n : ℕ) :
    (∑ p ∈ indices 9, low 9 1000000 n p) = (levels n).sum := by
  rw [show indices 9 = {2,3,5,7} by decide +kernel]
  simp [levels, Quad.pack, Quad.sum, Nat.add_assoc]

private theorem estimate {n D B k a t b M : ℕ} {pos m : ℕ → ℕ}
    (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) (ht : ∀ p, pos p < 9)
    (hw : n^D ≤ 2^B * ∏ p ∈ indices 9, top n 9 p ^ m (pos p))
    (hm : ∀ s < 9, m s ≤ k + (if s = 0 then a else 0) + (if s = t then b else 0) ∧ m s ≤ M) :
    D*1000000 ≤ k*(levels n).sum + a*loadAt n pos 0 + b*loadAt n pos t + 4*M + B/100 := by
  have h := weight_lower (pos:=pos) (m:=m) hn hn9 hw
  clear hn
  have htotal : ((Quad.pack pos).map m).sum ≤ 4*M := by
    have h2 := (hm _ (ht 2)).2
    have h3 := (hm _ (ht 3)).2
    have h5 := (hm _ (ht 5)).2
    have h7 := (hm _ (ht 7)).2
    simp only [Quad.map, Quad.pack, Quad.sum]
    omega
  have hub : ((Quad.pack pos).map m).dot (levels n) ≤
      k*(levels n).sum + a*loadAt n pos 0 + b*loadAt n pos t := by
    change (Quad.pack (fun p => m (pos p))).dot (Quad.pack (low 9 1000000 n)) ≤ _
    rw [← Quad.pack_dot, ← sum_eq, loadAt, loadAt, sum_filter, sum_filter]
    simp only [mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro p _
    have hu := Nat.mul_le_mul_right (low 9 1000000 n p) (hm _ (ht p)).1
    simpa only [Nat.add_mul, ite_mul, mul_ite, zero_mul, mul_zero] using hu
  exact h.trans (Nat.add_le_add (Nat.add_le_add hub htotal) le_rfl)

set_option maxHeartbeats 1800000 in
theorem forced_loads {n j : ℕ} (hij : 9 < j) (hj : j ≤ n/2)
    {pos : ℕ → ℕ} (ht : ∀ p, pos p < 9) (hd : ∀ p, top n 9 p ∣ n-pos p)
    (hbad : ¬∃ q : ℕ, q.Prime ∧ 9 ≤ q ∧ q ∣ Nat.gcd (n.choose 9) (n.choose j))
    (hn : 2^100000000 ≤ n) (hs : (levels n).sum ≤ 3025000) :
    79160 ≤ loadAt n pos 0 ∧ 99991 ≤ loadAt n pos 1 ∧ 14991 ≤ loadAt n pos 2 := by
  have hn9 : 9 ≤ n := by clear hn; omega
  have h0 := estimate (pos:=pos) (m:=P6N0.m) (k:=2) (a:=12) (t:=0) (b:=0) (M:=14)
    hn hn9 ht (P6N0.bound hij hj ht hd hbad) (by decide +kernel)
  have h1 := estimate (pos:=pos) (m:=P14N1.m) (k:=8) (a:=1) (t:=1) (b:=8) (M:=16)
    hn hn9 ht (P14N1.bound hij hj ht hd hbad) (by decide +kernel)
  have h2 := estimate (pos:=pos) (m:=P81N2.m) (k:=25) (a:=1) (t:=2) (b:=25) (M:=50)
    hn hn9 ht (P81N2.bound hij hj ht hd hbad) (by decide +kernel)
  have hlt := load_lt hn9 hd (s:=0) (by decide)
  clear hn
  omega

end Erdos699.Peaks.Nine
