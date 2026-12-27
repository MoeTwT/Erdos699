module

public import Erdos699.EightFirst
import all Erdos699.EightRamp
import all Erdos699.NineWeight

/-!
# Retaining the part of each peak still missing from the witness

A triangular cover pays for every prime power dividing both n - t and
some j - u with u ≤ t. Deduct the largest such valuation separately
at each prime, before applying the weighted comparison.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Residual
open Slots Finset Nine

set_option exponentiation.threshold 1000000000
set_option maxHeartbeats 2500000

def shared (n j t p : ℕ) : ℕ :=
  (range (t+1)).sup fun u => (Nat.gcd (n-t) (j-u)).factorization p

def remainderPow (n j t p : ℕ) : ℕ := p^(depth n 8 p - shared n j t p)

def effective (n j t p : ℕ) : ℕ := Nat.clog n (remainderPow n j t p ^ 1000000) - 1

def vector (n j : ℕ) (pos : ℕ → ℕ) : Quad := Quad.pack (fun p => effective n j (pos p) p)

theorem vector_le (n j : ℕ) (pos : ℕ → ℕ) : (vector n j pos).LE (levels n) := by
  have h (p : ℕ) (hp : p.Prime) : effective n j (pos p) p ≤ low 9 1000000 n p := by
    apply Nat.sub_le_sub_right _ 1
    apply Nat.clog_mono_right
    apply Nat.pow_le_pow_left
    apply Nat.pow_le_pow_right hp.pos
    apply (Nat.sub_le _ _).trans
    exact Finset.sup_le (fun s hs =>
      le_sup (f := fun t => (n-t).factorization p) (range_mono (by decide : 8 ≤ 9) hs))
  exact ⟨h 2 (by decide), h 3 (by decide), h 5 (by decide), h 7 (by decide)⟩

private theorem paid {n j F p t : ℕ} {m : ℕ → ℕ}
    (hij : 8 < j) (hj : j ≤ n/2) (hF : 0 < F) (hv : Covers j (n-j) F m)
    (hp : p.Prime) (ht : t < 8) :
    m t * shared n j t p ≤ F.factorization p := by
  obtain ⟨u, hu, he⟩ := exists_mem_eq_sup (range (t+1)) (by simp)
    (fun u => (Nat.gcd (n-t) (j-u)).factorization p)
  have hut : u ≤ t := Nat.le_of_lt_succ (mem_range.mp hu)
  let q := p ^ shared n j t p
  have hd : q ∣ Nat.gcd (n-t) (j-u) := by
    unfold q shared
    rw [he]
    exact Nat.ordProj_dvd _ _
  have hx : u ≡ j [MOD q] :=
    (Nat.modEq_iff_dvd' (by omega : u ≤ j)).mpr (hd.trans (Nat.gcd_dvd_right _ _))
  have hy : t-u ≡ n-j [MOD q] := by
    apply Nat.ModEq.add_left_cancel hx
    rw [Nat.add_sub_of_le hut, Nat.add_sub_of_le (by omega : j ≤ n)]
    exact (Nat.modEq_iff_dvd' (by omega : t ≤ n)).mpr (hd.trans (Nat.gcd_dvd_left _ _))
  apply (hp.pow_dvd_iff_le_factorization hF.ne').mp
  rw [Nat.mul_comm, pow_mul]
  simpa only [Nat.add_sub_of_le hut, q] using hv u (t-u) q (by omega) hx hy

private def toll (n j M : ℕ) (pos m : ℕ → ℕ) :=
  ∏ p ∈ indices 8, p^(m (pos p) * (depth n 8 p - shared n j (pos p) p) + M * Nat.log p 7)

private theorem sizes {n j F M : ℕ} {m pos : ℕ → ℕ}
    (hn : 8 ≤ n) (hm : ∑ s ∈ range 8, m s = M) (hF : 0 < F)
    (hb : ∀ p : ℕ, p.Prime → m (pos p) * shared n j (pos p) p ≤ F.factorization p)
    (hv : ∀ p t : ℕ, p.Prime → 8 ≤ p → t < 8 → top n 8 p ∣ n-t →
      m t * depth n 8 p ≤ F.factorization p)
    (ht : ∀ p, pos p < 8) (hd : ∀ p, top n 8 p ∣ n-pos p) :
    block n m ≤ F * toll n j M pos m := by
  have ha := block_pos hn m
  have hd' : 0 < toll n j M pos m := prod_pos (fun _ hp => pow_pos (mem_filter.mp hp).2.pos _)
  apply Nat.le_of_dvd (by positivity)
  apply (Nat.factorization_prime_le_iff_dvd ha.ne' (by positivity)).mp
  intro p hp
  rw [Nat.factorization_mul hF.ne' hd'.ne']
  simp only [add_apply, toll, E699Whole.prime_product_factorization (indices 8)
    (fun _ h => (mem_filter.mp h).2)]
  have hu := peak_cost hp hn (ht p) (hd p) hm
  by_cases h : p ∈ indices 8
  · rw [ite_eq_left h]
    have hh := hb p hp
    have he := Nat.mul_le_mul_left (m (pos p))
      (show depth n 8 p ≤ shared n j (pos p) p + (depth n 8 p - shared n j (pos p) p) by omega)
    rw [Nat.mul_add] at he
    omega
  · have hpi : 8 ≤ p := by simpa [indices, hp] using h
    rw [ite_eq_right h, add_zero]
    rw [Nat.log_of_lt (by omega : 7 < p), Nat.mul_zero, Nat.add_zero] at hu
    exact hu.trans (hv p (pos p) hp hpi (ht p) (hd p))

private theorem toll_eq (n j M : ℕ) (m pos : ℕ → ℕ) :
    toll n j M pos m = 420^M * ∏ p ∈ indices 8, remainderPow n j (pos p) p ^ m (pos p) := by
  unfold toll
  simp_rw [pow_add]
  rw [prod_mul_distrib, Nat.mul_comm (420^M)]
  congr 1
  · apply prod_congr rfl
    intro p _
    rw [remainderPow, ← pow_mul, Nat.mul_comm]
  · simp_rw [Nat.mul_comm M, pow_mul]
    rw [prod_pow, show (∏ p ∈ indices 8, p^Nat.log p 7) = 420 by decide +kernel]

theorem weighted {n j F M D E C : ℕ} {m pos : ℕ → ℕ}
    (hij : 8 < j) (hj : j ≤ n/2) (ht : ∀ p, pos p < 8)
    (hd : ∀ p, top n 8 p ∣ n-pos p)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hm : ∑ s ∈ range 8, m s = M) (hE : E+D = M)
    (hF : 0 < F) (hb : F ≤ C * n^D) (hv : Covers j (n-j) F m) :
    n^E ≤ 840^M * C * ∏ p ∈ indices 8, remainderPow n j (pos p) p ^ m (pos p) := by
  have h1 : n^M ≤ 2^M * block n m := by
    rw [← hm, block, ← prod_pow_eq_pow_sum, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
    apply prod_le_prod
    intro s hs
    rw [← mul_pow]
    exact Nat.pow_le_pow_left (by have := mem_range.mp hs; omega) _
  apply Nat.le_of_mul_le_mul_right _ (pow_pos (by omega : 0 < n) D)
  calc
    _ = n^M := by rw [← pow_add, hE]
    _ ≤ 2^M * (F * toll n j M pos m) :=
      h1.trans (Nat.mul_le_mul_left _ (sizes (by omega) hm hF
        (fun p hp => paid hij hj hF hv hp (ht p))
        (prime_bound hij hj hbad hF hv) ht hd))
    _ ≤ 2^M * (C * n^D * toll n j M pos m) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hb)
    _ = _ := by
      rw [toll_eq, show (840 : ℕ) = 2*420 by decide, mul_pow]
      exact (show ∀ a b c d e : ℕ, a * (b*c*(d*e)) = a*d*b*e*c by intros; ring) _ _ _ _ _

theorem weight_lower {n j D B : ℕ} {pos m : ℕ → ℕ}
    (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n)
    (hw : n^D ≤ 2^B * ∏ p ∈ indices 9, remainderPow n j (pos p) p ^ m (pos p)) :
    let w := (Quad.pack pos).map m
    D*1000000 ≤ w.dot (vector n j pos) + w.sum + B/100 := by
  let f := fun p => m (pos p)
  let U := fun p => effective n j (pos p) p + 1
  have hn' : 1 < n := lt_of_lt_of_le (by decide) hn9
  have hu : (∏ p ∈ indices 9, remainderPow n j (pos p) p ^ f p)^1000000 ≤
      n^(∑ p ∈ indices 9, f p * U p) := by
    rw [← prod_pow, ← prod_pow_eq_pow_sum]
    apply prod_le_prod
    intro p _
    rw [← pow_mul, Nat.mul_comm (f p), pow_mul, Nat.mul_comm (f p), pow_mul]
    apply Nat.pow_le_pow_left
    apply (Nat.le_pow_clog hn' _).trans
    apply Nat.pow_le_pow_right (Nat.zero_lt_of_lt hn')
    change Nat.clog n (remainderPow n j (pos p) p ^ 1000000) ≤ Nat.clog n (remainderPow n j (pos p) p ^ 1000000) - 1 + 1
    clear hn
    omega
  have he := Nine.exponent_le (d:=1000000) (D:=D) (B:=B) hn hn' (Z:=∑ p ∈ indices 9, f p * U p)
    (by
      rw [pow_mul]
      exact (Nat.pow_le_pow_left hw _).trans (by rw [mul_pow]; exact Nat.mul_le_mul_left _ hu))
  clear hn
  rw [Quad.pack_dot] at he
  have heq : (Quad.pack f).dot (Quad.pack U) =
      ((Quad.pack pos).map m).dot (vector n j pos) + ((Quad.pack pos).map m).sum := by
    simp only [Quad.pack, Quad.dot, Quad.map, Quad.sum, vector, U, f, Nat.mul_add, Nat.mul_one]
    omega
  rw [heq] at he
  dsimp only
  omega

theorem numerical {n j D M B C E F : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    {pos m : ℕ → ℕ} (ht : ∀ p, pos p < 8) (hd : ∀ p, top n 8 p ∣ n-pos p)
    (hF : 0 < F) (hb : F ≤ 2^B * n^D) (hv : Covers j (n-j) F m)
    (hm : ∑ s ∈ range 8, m s = M) (he : E+D=M) (hc : 840^M * 2^B ≤ 2^C) :
    E*1000000 ≤ ((Nine.Quad.pack pos).map m).dot (vector n j pos) +
      ((Nine.Quad.pack pos).map m).sum + C/100 := by
  apply weight_lower (pos:=pos) (m:=m) (large hij hj hbad) (by omega)
  have h := weighted hij hj ht hd hbad hm he hF hb hv
  rw [show indices 8 = indices 9 by decide +kernel] at h
  exact h.trans (Nat.mul_le_mul_right _ hc)

end Erdos699.Peaks.Eight.Residual
