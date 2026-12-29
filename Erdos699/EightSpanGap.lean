module

public import Erdos699.EightSpanBudget

/-! # Upper span for any two exceptional rows in the same cell -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Span
open Nine ProfileSpeed.Refined

set_option Elab.async false
set_option maxHeartbeats 2500000

def coarse (t : Cell) := max 20 ((3675000+3*lower t)/(12600+bonus t)+1)

def enough (t : Cell) (h : ℕ) := decide (20 ≤ h ∧
  41*(h+2) + 1000000*(2*(h+2)+28*(h+2)/83-1) + 3*lower t < (2350000+bonus t)*h)

def limit (t : Cell) := min 394 (Exact.retreat (enough t) 12 (coarse t))

theorem limit_spec {h : ℕ} {t : Cell} (hs : limit t ≤ h) (hcut : h < 394) :
    20 ≤ h ∧ 41*(h+2) + 1000000*(2*(h+2)+28*(h+2)/83-1) + 3*lower t <
      (2350000+bonus t)*h := by
  have hcoarse : ∀ b ≥ coarse t, enough t b = true := by
    intro b hb
    have he : 3675000+3*lower t < (12600+bonus t)*b := by
      rw [mul_comm (12600+bonus t)]
      exact (Nat.div_lt_iff_lt_mul (by omega : 0 < 12600+bonus t)).mp
        (Nat.lt_of_succ_le ((le_max_right _ _).trans hb))
    apply decide_eq_true
    refine ⟨(le_max_left _ _).trans hb, ?_⟩
    rw [add_mul] at he ⊢
    omega
  apply of_decide_eq_true
  exact (Exact.retreat_spec hcoarse 12).2 h (by unfold limit at hs; omega)

theorem gap {n m j k : ℕ}
    (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hik : 8 < k) (hk : k ≤ m/2)
    (hbad' : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (m.choose 8) (m.choose k))
    (he : pairedProfile (levels n) = pairedProfile (levels m)) :
    m < n^(limit (pairedProfile (levels n))) := by
  apply Exact.upper_of_orders hij hj hbad hik hk hbad' he
  obtain ⟨hx,hz,hzn,hl,hu⟩ := window hij hj hbad
  obtain ⟨hy,hw,hwm,_⟩ := window hik hk hbad'
  rw [← he] at hy
  intro h hs hcut
  obtain ⟨K,hK,hv⟩ := orders hz hw (hzn.trans (he.trans hwm.symm)) hx hy hl hu h
  obtain ⟨h20,hstrict⟩ := limit_spec hs hcut
  exact ⟨h20,K,hK,Nat.lt_of_add_lt_add_right (hstrict.trans_le hv)⟩

end Erdos699.Peaks.Eight.Span
