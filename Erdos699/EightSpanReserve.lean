module

public import Erdos699.EightSpanBudget
import all Erdos699.EightSpanBudget
import all Erdos699.EightTransfer
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# Three extra orders from the second derivative

Give each of four primes one reserve order and give a second reserve
to a largest coordinate. Differentiating once loses no paid order.
Differentiating twice can lose just one at each of the three smaller
coordinates. Their sum is at most three quarters of the total.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Span.Jets
open Nine ProfileCover ProfileSpeed.Refined Centered

set_option Elab.async false
set_option maxHeartbeats 2600000

def value (x y : Quad) (h : ℕ) (K : ℕ → ℕ) := min (K 2*x.a) (h*y.a) +
  min (K 3*x.b) (h*y.b) + min (K 5*x.c) (h*y.c) + min (K 7*x.d) (h*y.d)

private def reserveAt (q p : ℕ) : ℕ := if p = q then 2 else 1

private def lossAt (q p a : ℕ) : ℕ := if p = q then 0 else a

private theorem one {k a b i : ℕ} (q p : ℕ) (hi : i < 3) :
    min (k*a) b ≤ min ((k + reserveAt q p - i)*a) b + (i/2)*lossAt q p a := by
  have h (c : ℕ) (hc : k ≤ k + reserveAt q p - i + c) :
      min (k*a) b ≤ min ((k + reserveAt q p - i)*a) b + c*a := by
    have hv := Nat.mul_le_mul_right a hc
    rw [Nat.add_mul] at hv
    omega
  by_cases he : p = q
  · simpa only [lossAt,ite_eq_left he,mul_zero,zero_mul] using
      h 0 (by simp only [reserveAt,ite_eq_left he]; omega)
  simpa only [lossAt,ite_eq_right he] using h (i/2) (by simp only [reserveAt,ite_eq_right he]; omega)

private theorem reserveAt_spec {x y : Quad} {h q : ℕ} {K : ℕ → ℕ}
    (hk : K 2+K 3+K 5+K 7 ≤ 4*h+3)
    (hc : reserveAt q 2+reserveAt q 3+reserveAt q 5+reserveAt q 7 = 5)
    (hl : lossAt q 2 x.a + lossAt q 3 x.b + lossAt q 5 x.c + lossAt q 7 x.d ≤ 2000000) :
    ∃ R : ℕ → ℕ, R 2+R 3+R 5+R 7 ≤ 4*(h+2) ∧
      ∀ i < 3, value x y h K ≤ value x y h (fun p => R p - i) + 1000000*i := by
  refine ⟨fun p => K p + reserveAt q p, by dsimp only; omega, ?_⟩
  intro i hi
  have ha := one (k:=K 2) (a:=x.a) (b:=h*y.a) q 2 hi
  have hb := one (k:=K 3) (a:=x.b) (b:=h*y.b) q 3 hi
  have hc' := one (k:=K 5) (a:=x.c) (b:=h*y.c) q 5 hi
  have hd := one (k:=K 7) (a:=x.d) (b:=h*y.d) q 7 hi
  have ht := Nat.mul_le_mul_left (i/2) hl
  simp only [Nat.mul_add] at ht
  dsimp only [value]
  omega

theorem reserve {x y : Quad} {h : ℕ} {K : ℕ → ℕ}
    (hk : K 2+K 3+K 5+K 7 ≤ 4*h+3) (hx : 3*x.sum ≤ 8000000) :
    ∃ R : ℕ → ℕ, R 2+R 3+R 5+R 7 ≤ 4*(h+2) ∧
      ∀ i < 3, value x y h K ≤ value x y h (fun p => R p - i) + 1000000*i := by
  by_cases ha : x.b+x.c+x.d ≤ 2000000
  · exact reserveAt_spec (q:=2) hk (by decide) (by simpa [lossAt] using ha)
  by_cases hb : x.a+x.c+x.d ≤ 2000000
  · exact reserveAt_spec (q:=3) hk (by decide) (by simpa [lossAt] using hb)
  by_cases hc : x.a+x.b+x.d ≤ 2000000
  · exact reserveAt_spec (q:=5) hk (by decide) (by simpa [lossAt] using hc)
  refine reserveAt_spec (q:=7) hk (by decide) ?_
  simp [lossAt]
  unfold Quad.sum at hx
  omega

theorem extra_bound (t : Cell) : extra t ≤ 13000 := by
  let r := reconstructed t
  have hs : 10847008 ≤ r.sum := by simp only [r,reconstructed,Quad.sum]; omega
  have ha : 2711752 ≤ high r := by
    simp only [high,Quad.sum] at *
    omega
  have hb : 5423504 ≤ pair r := by
    have h : r.a+r.b ≤ pair r := (le_max_left _ _).trans (le_max_left _ _)
    have k : r.c+r.d ≤ pair r :=
      (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    unfold Quad.sum at hs
    omega
  unfold r at ha hb
  dsimp only [extra]
  omega

theorem small {x : Quad} {t : Cell} (hx : (trim x).sum ≤ 2470587) :
    3 * (raise (trim x) (extra t)).sum ≤ 8000000 := by
  have h := extra_bound t
  simp only [raise,Quad.sum] at hx ⊢
  omega

end Erdos699.Peaks.Eight.Span.Jets
