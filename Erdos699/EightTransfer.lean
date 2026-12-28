module

public import Erdos699.OrderTransfer
public import Erdos699.EightAbsProfile
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation

/-!
# Interpolation orders from a common profile

The transfer lemma amortizes the difference between the sum of
coordinatewise minima and the smaller of the two row totals.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Transfer
open Nine

set_option maxHeartbeats 3000000

def bonus (L : ℕ) := (120584*L)/1000000

def span (L : ℕ) := max 116 (5013000/(12600+bonus L)+1)

private def entries (x : Quad) (i : Fin 4) : ℕ := ![x.a,x.b,x.c,x.d] i

/-- Specialize the transfer estimate to the four prime positions.
Both the common mass and the individual totals may be supplied by a
different method in each application. -/
theorem four_orders {x y : Quad} {L T O G : ℕ}
    (ho : O ≤ min x.a y.a + min x.b y.b + min x.c y.c + min x.d y.d)
    (hs : T ≤ x.sum) (ht : T ≤ y.sum)
    (hg : 1000000*G ≤ (1000000-L)*O + L*T)
    (hl : (⟨L,L,L,L⟩ : Quad).LE x) (hu : x.LE ⟨999999,999999,999999,999999⟩) (h : ℕ) :
    ∃ K : ℕ → ℕ, K 2 + K 3 + K 5 + K 7 ≤ 4*h+3 ∧
      G*h ≤ min (K 2*x.a) (h*y.a) + min (K 3*x.b) (h*y.b) +
        min (K 5*x.c) (h*y.c) + min (K 7*x.d) (h*y.d) := by
  simp only [Quad.LE,Quad.sum] at hl hu hs ht
  have hL : L ≤ 1000000 := by omega
  have lower (i : Fin 4) : L ≤ entries x i := by
    fin_cases i
    · exact hl.1
    · exact hl.2.1
    · exact hl.2.2.1
    · exact hl.2.2.2
  have upper (i : Fin 4) : entries x i ≤ 1000000 := by
    fin_cases i
    · exact hu.1.trans (by decide)
    · exact hu.2.1.trans (by decide)
    · exact hu.2.2.1.trans (by decide)
    · exact hu.2.2.2.trans (by decide)
  obtain ⟨k,hk,hv⟩ := OrderTransfer.redistribute Finset.univ (entries x) (entries y)
    h (by decide : 0 < 1000000) hL (fun i _ _ => upper i) (fun i _ _ => lower i)
  rw [Fin.sum_univ_four, Finset.card_univ, Fintype.card_fin] at hk
  let K (p : ℕ) := if p = 2 then k 0 else if p = 3 then k 1 else if p = 5 then k 2 else k 3
  refine ⟨K,?_,?_⟩
  · change k 0 + k 1 + k 2 + k 3 ≤ 4*h+3
    omega
  · simp only [Fin.sum_univ_four] at hv
    change h*((1000000-L)*(min x.a y.a + min x.b y.b + min x.c y.c + min x.d y.d) +
      L*min (x.a+x.b+x.c+x.d) (y.a+y.b+y.c+y.d)) ≤
      1000000*(min (K 2*x.a) (h*y.a) + min (K 3*x.b) (h*y.b) +
        min (K 5*x.c) (h*y.c) + min (K 7*x.d) (h*y.d)) at hv
    refine Nat.le_of_mul_le_mul_left ?_ (by decide : 0 < 1000000)
    refine le_trans ?_ (le_trans (Nat.mul_le_mul_left h (Nat.add_le_add
      (Nat.mul_le_mul_left (1000000-L) ho) (Nat.mul_le_mul_left L (le_min hs ht)))) hv)
    rw [← mul_assoc, mul_comm _ h]
    exact Nat.mul_le_mul_left h hg

/-- The interpolation budget depends only on a lower bound for the
first row. Neither the offsets nor the second-row floor are prescribed. -/
theorem orders {x y : Quad} {L : ℕ} (hx : pairedBounds x) (hy : pairedBounds y)
    (he : pairedProfile x = pairedProfile y)
    (hl : (⟨L,L,L,L⟩ : Quad).LE x) (hu : x.LE ⟨999999,999999,999999,999999⟩) (h : ℕ) :
    ∃ K : ℕ → ℕ, K 2 + K 3 + K 5 + K 7 ≤ 4*h+3 ∧
      (2350000+bonus L)*h ≤ min (K 2*x.a) (h*y.a) + min (K 3*x.b) (h*y.b) +
        min (K 5*x.c) (h*y.c) + min (K 7*x.d) (h*y.d) := by
  refine four_orders (paired_overlap hx hy he) hx.1 hy.1 ?_ hl hu h
  simp only [Quad.LE] at hl hu
  unfold bonus
  omega

theorem budget {L h : ℕ} (hs : span L ≤ h) :
    41*(h+3) + 1000000*(2*(h+3)+28*(h+3)/83-2) < (2350000+bonus L)*h := by
  have he : 5013000 < (12600+bonus L)*h := by
    rw [mul_comm]
    exact (Nat.div_lt_iff_lt_mul (by omega : 0 < 12600+bonus L)).mp
      (Nat.lt_of_succ_le ((le_max_right _ _).trans hs))
  rw [add_mul] at he ⊢
  omega

end Erdos699.Peaks.Eight.Transfer
