module

public import Erdos699.EightSevenPower5102

/-! # A square-root gap for the two length-three falling products together -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Residual
open Slots Nine ShortSpan
set_option Elab.async false
set_option exponentiation.threshold 1000000000

private theorem half_bound {n x : ℕ} (hn : 16 ≤ n) (hx : 2*x < n) : x < n-7 := by
  omega

private theorem product_lt {n a b u : ℕ} (hn : 0 < n) (hu0 : 0 < u)
    (h1024 : u^10 ≤ n) (hl : a^1000000 < n^221900) (hr' : b^1000000 < n^221900) :
    u*(a*b)^2 < n := by
  have hpow : u^500000 ≤ n^56200 := by
    have h := Nat.pow_le_pow_left h1024 50000
    rw [← pow_mul] at h
    exact h.trans (Nat.pow_le_pow_right hn (by decide))
  have hab : (a*b)^1000000 < n^443800 := by
    rw [mul_pow, show 443800 = 221900 + 221900 by decide, pow_add]
    exact Nat.mul_lt_mul_of_lt_of_lt hl hr'
  have h2 : u*(a*b)^2 < n := by
    by_contra! ha
    have hw := Nat.pow_le_pow_left ha 500000
    rw [mul_pow, ← pow_mul] at hw
    have hu := Nat.mul_lt_mul_of_pos_left hab (show 0 < u^500000 from Nat.pow_pos hu0)
    have hv := Nat.mul_le_mul_right (n^443800) hpow
    rw [← pow_add] at hv
    exact (hw.trans_lt hu).not_ge hv
  exact h2

private theorem high_ten {x n k : ℕ} (hx : 0 < x) (hk : 10 ≤ k) (h : x^k ≤ n) :
    x^10 ≤ n := (Nat.pow_le_pow_right hx hk).trans h

private theorem gap_right {n c : ℕ} (hn : 0 < n) (hh : n^622700 < c^1000000) : n < c^2 := by
  by_contra! hc
  have hu := Nat.pow_le_pow_left hc 500000
  rw [← pow_mul] at hu
  exact hh.not_ge (hu.trans (Nat.pow_le_pow_right hn (by decide)))

/-- On the two sides of a bad column, the product of the 7-parts of the
falling triples is smaller than the square root of the row height n-7. -/
theorem seven_gap5102 {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩) :
    let val := fun x : ℕ => 7^(x.factorization 7)
    let fall := fun x : ℕ => x*(x-1)*(x-2)
    (val (fall j) * val (fall (n-j))) ^ 2 < n-7 ∧
      n < val (n.choose j)^2 := by
  obtain ⟨hh,hl,hr'⟩ := seven_columns5102 hij hj hbad hr
  let a := 7^((j*(j-1)*(j-2)).factorization 7)
  let b := 7^(((n-j)*(n-j-1)*(n-j-2)).factorization 7)
  let c := 7^((n.choose j).factorization 7)
  have hn : 0 < n := by omega
  have hn16 : 16 ≤ n := by omega
  have h1024 := high_ten (x:=2) (n:=n) (by decide) (by decide : 10 ≤ 500000000)
    (PeakBoundary.triple_large hij hj hbad (Or.inr (Or.inl hr)))
  have h2 := product_lt (a:=a) (b:=b) hn (by decide : 0 < 2) h1024 hl hr'
  change (a*b)^2 < n-7 ∧ n < c^2
  exact ⟨half_bound hn16 h2, gap_right hn hh⟩

end Erdos699.Peaks.Eight.Residual
