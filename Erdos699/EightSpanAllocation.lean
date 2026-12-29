module

public import Erdos699.EightSpanReserve
import all Erdos699.EightSpanBudget
import all Erdos699.EightTransfer
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-! # Using the full fractional transfer by allowing three extra orders -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Span.Jets
open Nine ProfileSpeed.Refined Centered

set_option Elab.async false
set_option maxHeartbeats 2600000

private theorem four {x y : Quad} {L T O G M : ℕ} (hM : 0 < M)
    (ho : O ≤ min x.a y.a + min x.b y.b + min x.c y.c + min x.d y.d)
    (hs : T ≤ x.sum) (ht : T ≤ y.sum)
    (hg : M*G ≤ (M-L)*O + L*T)
    (hl : (⟨L,L,L,L⟩ : Quad).LE x) (hu : x.LE ⟨M,M,M,M⟩) (h : ℕ) :
    ∃ K : ℕ → ℕ, K 2 + K 3 + K 5 + K 7 ≤ 4*h+3 ∧
      G*h ≤ min (K 2*x.a) (h*y.a) + min (K 3*x.b) (h*y.b) +
        min (K 5*x.c) (h*y.c) + min (K 7*x.d) (h*y.d) := by
  simp only [Quad.LE,Quad.sum] at hl hu hs ht
  have hL : L ≤ M := by omega
  have lower (i : Fin 4) : L ≤ Transfer.entries x i := by
    fin_cases i
    · exact hl.1
    · exact hl.2.1
    · exact hl.2.2.1
    · exact hl.2.2.2
  have upper (i : Fin 4) : Transfer.entries x i ≤ M := by
    fin_cases i
    · exact hu.1
    · exact hu.2.1
    · exact hu.2.2.1
    · exact hu.2.2.2
  obtain ⟨k,hk,hv⟩ := OrderTransfer.redistribute Finset.univ (Transfer.entries x) (Transfer.entries y)
    h hM hL (fun i _ _ => upper i) (fun i _ _ => lower i)
  rw [Fin.sum_univ_four, Finset.card_univ, Fintype.card_fin] at hk
  let K (p : ℕ) := if p = 2 then k 0 else if p = 3 then k 1 else if p = 5 then k 2 else k 3
  refine ⟨K,?_,?_⟩
  · change k 0 + k 1 + k 2 + k 3 ≤ 4*h+3
    omega
  · simp only [Fin.sum_univ_four] at hv
    change h*((M-L)*(min x.a y.a + min x.b y.b + min x.c y.c + min x.d y.d) +
      L*min (x.a+x.b+x.c+x.d) (y.a+y.b+y.c+y.d)) ≤
      M*(min (K 2*x.a) (h*y.a) + min (K 3*x.b) (h*y.b) +
        min (K 5*x.c) (h*y.c) + min (K 7*x.d) (h*y.d)) at hv
    refine Nat.le_of_mul_le_mul_left ?_ hM
    refine le_trans ?_ (le_trans (Nat.mul_le_mul_left h (Nat.add_le_add
      (Nat.mul_le_mul_left (M-L) ho) (Nat.mul_le_mul_left L (le_min hs ht)))) hv)
    rw [← mul_assoc, mul_comm _ h]
    exact Nat.mul_le_mul_left h hg


private theorem mono {x y z w : Quad} {h : ℕ} {K : ℕ → ℕ} (hx : z.LE x) (hy : w.LE y) :
    value z w h K ≤ value x y h K := by
  have step {a b c e f g : ℕ} (hab : a ≤ b) (hef : e ≤ f) :
      min (c*a) (g*e) ≤ min (c*b) (g*f) :=
    min_le_min (Nat.mul_le_mul_left _ hab) (Nat.mul_le_mul_left _ hef)
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (step hx.1 hy.1)
    (step hx.2.1 hy.2.1)) (step hx.2.2.1 hy.2.2.1)) (step hx.2.2.2 hy.2.2.2)

theorem allocate {x y z w : Quad} {t : Cell}
    (hz : pairedBounds z) (hw : pairedBounds w)
    (he : pairedProfile z = pairedProfile w)
    (hx : (raise z (extra t)).LE x) (hy : (raise w (extra t)).LE y)
    (hs : 3 * (raise z (extra t)).sum ≤ 8000000)
    (hl : let L := lower t; (⟨L,L,L,L⟩ : Quad).LE (raise z (extra t)))
    (hu : let M := upper t; (raise z (extra t)).LE ⟨M,M,M,M⟩) (h : ℕ) :
    ∃ R : ℕ → ℕ, R 2+R 3+R 5+R 7 ≤ 4*(h+2) ∧
      ∀ i < 3, (2350000+bonus t)*h ≤ value x y h (fun p => R p - i) + 1000000*i := by
  let d := extra t
  have hr (a : Quad) (ha : pairedBounds a) : 2470584+4*d ≤ (raise a d).sum := by
    have h₀ := ha.1
    simp only [Quad.sum,raise] at h₀ ⊢
    omega
  have ho : 2350000+4*d ≤
      min (raise z d).a (raise w d).a + min (raise z d).b (raise w d).b +
      min (raise z d).c (raise w d).c + min (raise z d).d (raise w d).d := by
    have h₀ := paired_overlap hz hw he
    simp only [raise, min_add_add_right]
    omega
  have hlm : lower t ≤ upper t := hl.1.trans hu.1
  have hp : 0 < upper t := ((positive t).trans_le (Nat.le_add_right _ (extra t))).trans_le hlm
  obtain ⟨K,hK,hv⟩ := four hp ho (hr z hz) (hr w hw) (gain_bound hlm) hl hu h
  obtain ⟨R,hR,hpaid⟩ := reserve (y:=raise w d) hK hs
  exact ⟨R,hR,fun i hi => hv.trans ((hpaid i hi).trans (Nat.add_le_add_right (mono hx hy) _))⟩

end Erdos699.Peaks.Eight.Span.Jets
