module

public import Erdos699.EightSpanCrossRoot
import all Erdos699.EightTripleBudget
import all Erdos699.EightThreeGrowth

/-!
# The first three steps in the separation of the five placements

The same first-order polynomial works for all three steps of an
ordered pair. Each of the sixteen choices of four minima is bounded
using the corresponding subset and its complement on the two rows.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.ShortSpan.Three
open Nine

set_option Elab.async false
set_option maxHeartbeats 5500000
set_option exponentiation.threshold 1000000000

private def stepOK (P Q : List ℕ) (l r : ℕ) : Bool :=
  [false,true].all fun i => [false,true].all fun j =>
    [false,true].all fun k => [false,true].all fun h =>
      let s : Mark := ⟨i,j,k,h⟩
      decide (1000000*(1000+r)+2000 ≤ 1000*readBound P s + l*readBound Q s.flip)

private theorem steps {u v : Quad} (hc : Cross u v) :
    stepOK (crossTable u) (crossTable v) 1000 1300 = true ∧
    stepOK (crossTable u) (crossTable v) 1300 1550 = true ∧
    stepOK (crossTable u) (crossTable v) 1550 1650 = true := by
  rcases hc with ⟨h,h'⟩|⟨h,h'⟩
  · rcases h with rfl|rfl <;> rcases h' with rfl|rfl|rfl <;> decide +kernel
  · rcases h with rfl|rfl|rfl <;> rcases h' with rfl|rfl <;> decide +kernel

private theorem step_budget {P Q : List ℕ} {x y : Quad} (hx : Profile P x) (hy : Profile Q y)
    {l r : ℕ} (h : stepOK P Q l r = true) :
    1000000*(1000+r)+2000 ≤ mass x y 1 l := by
  have mem (i : Bool) : i ∈ [false,true] := by cases i <;> simp
  have bound (s : Mark) : 1000000*(1000+r)+2000 ≤ 1000*s.part x + l*s.flip.part y := by
    refine le_trans ?_ (Nat.add_le_add (Nat.mul_le_mul_left _ (hx s))
      (Nat.mul_le_mul_left _ (hy s.flip)))
    obtain ⟨i,j,k,z⟩ := s
    simp only [stepOK, List.all_eq_true] at h
    exact of_decide_eq_true (h i (mem i) j (mem j) k (mem k) z (mem z))
  let s : Mark := ⟨decide (1000*1*x.a ≤ l*y.a),decide (1000*1*x.b ≤ l*y.b),
    decide (1000*1*x.c ≤ l*y.c),decide (1000*1*x.d ≤ l*y.d)⟩
  refine (bound s).trans_eq ?_
  unfold mass
  rw [← pick, ← pick, ← pick, ← pick]
  simp only [Mark.part, Mark.flip, s]
  ring

private theorem growth_from {n m j k e : ℕ}
    (he : 30 ≤ e) (hbase : 2^e ≤ n)
    (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hik : 8 < k) (hk : k ≤ m/2)
    (hbad' : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (m.choose 8) (m.choose k))
    (hc : Cross (residues n 3) (residues m 3))
    (hx : Profile (crossTable (residues n 3)) (levels n))
    (hy : Profile (crossTable (residues m 3)) (levels m))
    (hlt : n < m) : n^1650 ≤ m^1000 := by
  have hn : 2^30 ≤ n := (Nat.pow_le_pow_right (by decide : 0 < 2) he).trans hbase
  obtain ⟨q,hq,hnz,hh⟩ := cross_form hc (by exact_mod_cast hn : 2^30 ≤ (n:ℤ))
    (by exact_mod_cast hlt.le : (n:ℤ) ≤ m)
  have step {l r : ℕ} (hl : n^l ≤ m^1000)
      (ho : stepOK (crossTable (residues n 3)) (crossTable (residues m 3)) l r = true) :
      n^r ≤ m^1000 := by
    by_contra! hu
    have ht : (n*m)^1000 ≤ n^(1000+r) := by
      rw [mul_pow, pow_add]
      exact Nat.mul_le_mul_left _ hu.le
    exact exclude hij hj hbad hik hk hbad' (by decide : 1 ≤ 2) hl ht (step_budget hx hy ho)
      hq hnz (by rw [Nat.cast_mul]; exact hh)
  obtain ⟨ha,hb,hc'⟩ := steps hc
  exact step (step (step (Nat.pow_le_pow_left hlt.le _) ha) hb) hc'

theorem cross_growth {n m j k : ℕ}
    (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hik : 8 < k) (hk : k ≤ m/2)
    (hbad' : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (m.choose 8) (m.choose k))
    (hc : Cross (residues n 3) (residues m 3))
    (hx : Profile (crossTable (residues n 3)) (levels n))
    (hy : Profile (crossTable (residues m 3)) (levels m))
    (hlt : n < m) : n^1650 ≤ m^1000 := by
  exact growth_from (by decide : 30 ≤ 100000000) (large hij hj hbad)
    hij hj hbad hik hk hbad' hc hx hy hlt

end Erdos699.Peaks.Eight.ShortSpan.Three
