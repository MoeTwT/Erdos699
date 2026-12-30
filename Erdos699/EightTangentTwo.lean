module

public import Erdos699.EightTangentDigit

/-! # Removing two high blocks from each row

Choose any two primes independently in each row. Their credited powers
can be omitted before applying the product test. The remaining product
depends only on n and the choices. The local version allows both choices
to depend on the column and keeps the same strong mark throughout.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Pencil
open Finset Slots Residual Solo
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 2800000
set_option exponentiation.threshold 1000000000

def leftover (n a b p : ℕ) :=
  p^(depth n 8 p - if p = a ∨ p = b then credit n p else 0)

def rowTest (n : ℕ) (a b : ℕ → ℕ) : ℕ :=
  ∏ p ∈ relevant n, (leftover n (a (slot n p)) (b (slot n p)) p)^(orders (slot n p)/3)

def cellTest (n j t s a b : ℕ) : ℕ :=
  ∏ p ∈ cellSet n j t s, leftover n a b p

variable {n j : ℕ}

theorem payment_le {V : Field} {p a b : ℕ}
    (h0 : p = a → pays n j p (V (slot n p) (j % top n 8 p) 0))
    (h1 : p = b → pays n j p (V (slot n p) (j % top n 8 p) 1)) :
    p^(depth n 8 p - taken V n j p (slot n p) (j % top n 8 p) (depth n 8 p)) ∣
      leftover n a b p := by
  apply pow_dvd_pow
  apply Nat.sub_le_sub_left
  split
  · rename_i h
    apply le_of_not_gt
    intro hc
    apply Nat.findGreatest_is_greatest hc (credit_le n p)
    rcases h with ha|hb
    · rcases h0 ha with hz|hd
      · exact Or.inl hz
      exact Or.inr ⟨0,by decide,hd⟩
    rcases h1 hb with hz|hd
    · exact Or.inl hz
    exact Or.inr ⟨1,by decide,hd⟩
  exact Nat.zero_le _

variable (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩)
include hij hj hbad hr

theorem two_per_row (a b : ℕ → ℕ) : n^89841 < rowTest n a b ^ 1000000 := by
  choose v hv hp using block_payment hij hj hbad
  let V : Field := fun t _ u => if u = 0 then v (a t) else v (b t)
  have hV : admissible V := by
    intro t s u _ _ _
    unfold V
    split <;> apply hv
  apply (missing_bound hij hj hbad hr V hV).trans_le
  apply Nat.pow_le_pow_left
  apply Nat.le_of_dvd
  · exact prod_pos fun p h => pow_pos (pow_pos (Nat.zero_lt_of_lt (mem_filter.mp h).2) _) _
  apply prod_dvd_prod_of_dvd
  intro p h
  apply pow_dvd_pow_of_dvd
  apply payment_le
  · intro ha
    change pays n j p (v (a (slot n p)))
    rw [← ha]
    exact hp p h
  intro hb
  change pays n j p (v (b (slot n p)))
  rw [← hb]
  exact hp p h

omit hbad in
theorem row_exclusion (a b : ℕ → ℕ) (h : rowTest n a b ^ 1000000 ≤ n^89841) :
    ∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j) :=
  Classical.byContradiction fun hf => (two_per_row hij hj hf hr a b).not_ge h

theorem two_at_mark :
    ∃ t s : ℕ, t < 8 ∧ s ≤ t ∧ t ≠ 5 ∧ s ∈ strongMarks n j t ∧
      resists n j t s ∧ ∀ a b : ℕ, n^89841 < cellTest n j t s a b ^ 44000000 := by
  obtain ⟨t,s,ht,hs,ht5,hm,h⟩ := strong_cell hij hj hbad hr
  choose v hv hp using block_payment hij hj hbad
  refine ⟨t,s,ht,hs,ht5,hm,h,fun a b => ?_⟩
  apply (h (v a) (v b) (hv a) (hv b)).trans_le
  apply Nat.pow_le_pow_left
  apply Nat.le_of_dvd
  · exact prod_pos fun p hc => pow_pos (cell_prime hc).1.pos _
  apply prod_dvd_prod_of_dvd
  intro p hc
  have hx : p ∈ relevant n := (mem_filter.mp (mem_filter.mp hc).1).1
  obtain ⟨_,_,ht',hs'⟩ := cell_prime hc
  rw [← ht',← hs']
  apply payment_le
  · intro ha
    change pays n j p (v a)
    rw [← ha]
    exact hp p hx
  intro hb
  change pays n j p (v b)
  rw [← hb]
  exact hp p hx

end Erdos699.Peaks.Eight.Quint.Pencil
