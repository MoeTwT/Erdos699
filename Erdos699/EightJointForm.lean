module

public import Erdos699.EightJointBand
public import Erdos699.EightJointErrors
public import Erdos699.EightLineCoverLoss

/-!
# Simultaneous approximation on an exceptional row

A small linear form would force all prime powers to divide the product of
the error factors and the five consecutive factors from a single projection.
The large-prime lower bound rules this out. No upper bound on n is used.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.JointForm
open Finset Slots PairMass SplitSieve

set_option Elab.async false
set_option maxHeartbeats 1700000
set_option exponentiation.threshold 2000000000

variable {n j x y : ℕ} {a b c d : ℤ}

theorem independent (h : Fails n j) (hx : Allowed n x) (hy : Allowed n y)
    (hy' : 8 ≤ y) (hne : x+y ≠ n)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : 0 < b) (hc : 0 ≤ c) (hc' : 2*c ≤ a+b)
    (he : a*x+b*y-c*n = d) :
    n < (max b.natAbs d.natAbs)^3000 := by
  obtain ⟨A,l,hl⟩ := projection (d := d) ha hab hb hc hc'
  let Z := bandProduct (A.eval n x y) l
  have hz : 0 < Z ∧ Z ≤ (16*n)^5 := band_size (axis_size h hx hy hy' hne A) l
  have hd : (∏ p ∈ primes n, top n 8 p) ∣ cost a b c d * Z := by
    apply all_dvd
    intro p hp
    obtain ⟨ht,_,hn,_,_⟩ := point h.1 h.2.1 h.2.2 hp
    obtain ⟨hr,hxq⟩ := hx.2 p hp
    obtain ⟨hs,hyq⟩ := hy.2 p hp
    by_cases hz' : error a b c d (n%p) (x%p) (y%p) = 0
    · apply dvd_mul_of_dvd_right
      have hu := hl (n%p:ℕ) (x%p:ℕ) (y%p:ℕ) (by omega) (by omega) (by omega)
        (by omega) (by omega) (sub_eq_zero.mp hz')
      apply band_dvd _ hu (axis_dvd A hn hxq hyq)
      cases A <;> simp only [Axis.eval] <;> omega
    · apply dvd_mul_of_dvd_left
      apply cost_dvd ht hr hs hz'
      have hv := dvd_sub (dvd_mul_of_dvd_right (cast_dvd hn) c)
        (dvd_add (dvd_mul_of_dvd_right (cast_dvd hxq) a) (dvd_mul_of_dvd_right (cast_dvd hyq) b))
      unfold error
      rw [← he]
      convert hv using 1
      ring
  have hn := h.1
  have hj := h.2.1
  have hn' : 1 < n := by omega
  by_contra! hv
  have hm := cost_small (large h.1 hj h.2.2) hn' ha hab hb hc hc' hv
  exact (LineCover.high_with h.1 hj h.2.2 hm).not_ge
    ((Nat.le_of_dvd (Nat.mul_pos cost_pos hz.1) hd).trans (Nat.mul_le_mul_left _ hz.2))

theorem two_columns {k : ℕ} (h : Fails n j) (h' : Fails n k)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : 0 < b) (hc : 0 ≤ c) (hc' : 2*c ≤ a+b) :
    n < (max b.natAbs (a*j+b*k-c*n).natAbs)^3000 := by
  have hj := lower h
  have hk := lower h'
  exact independent h (both h).1 (both h').1 h'.1.le (by omega) ha hab hb hc hc' rfl

/-- A pair with a small rational ratio would make the form vanish exactly. -/
theorem ratio {k : ℕ} (h : Fails n j) (h' : Fails n k) (hne : j ≠ k)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : 0 < b) (he : a*k = b*j) :
    n < b.natAbs^3000 := by
  have hk := lower h'
  have hi := independent h (both h').2 (both h).1 h.1.le (by omega)
    ha hab hb ha (by omega) (d := 0) (by rw [Nat.cast_sub (by omega), mul_sub, he]; ring)
  simpa using hi

end Erdos699.Peaks.Eight.JointForm
