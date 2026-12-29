module

public import Erdos699.CenteredLevels
public import Erdos699.EightExactGap

/-!
# A span bound using the largest donor in the cell

Only the levels at the smaller row are translated. Their common profile
with the larger row is unchanged. All orders are then used on the original
levels, so the divisibility argument works without any modification.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Centered
open Nine ProfileSpeed.Refined

set_option maxHeartbeats 2400000
set_option maxRecDepth 16000
set_option Elab.async false

def coarse (L M : ℕ) := max 20 ((3675000+3*L)/(12600+gain L M)+1)

def enough (L M h : ℕ) := decide (20 ≤ h ∧
  41*(h+2) + 1000000*(2*(h+2)+28*(h+2)/83-1) + 3*L < (2350000+gain L M)*h)

/-- Above 393 the older gap theorem already suffices. -/
def span (L M : ℕ) := min 394 (Exact.retreat (enough L M) 12 (coarse L M))

theorem span_spec {h L M : ℕ} (hs : span L M ≤ h) (hcut : h < 394) :
    20 ≤ h ∧ 41*(h+2) + 1000000*(2*(h+2)+28*(h+2)/83-1) + 3*L <
      (2350000+gain L M)*h := by
  have high : ∀ b ≥ coarse L M, enough L M b = true := by
    intro b hb
    have he : 3675000+3*L < (12600+gain L M)*b := by
      rw [mul_comm (12600+gain L M)]
      exact (Nat.div_lt_iff_lt_mul (by omega : 0 < 12600+gain L M)).mp
        (Nat.lt_of_succ_le ((le_max_right _ _).trans hb))
    apply decide_eq_true
    refine ⟨(le_max_left _ _).trans hb, ?_⟩
    rw [add_mul] at he ⊢
    omega
  apply of_decide_eq_true
  exact (Exact.retreat_spec high 12).2 h (by unfold span at hs; omega)

theorem upper {n m j k L : ℕ}
    (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hik : 8 < k) (hk : k ≤ m/2)
    (hbad' : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (m.choose 8) (m.choose k))
    (he : pairedProfile (levels n) = pairedProfile (levels m))
    (ht : light (levels n)) (hL : 0 < L)
    (hl : (⟨L,L,L,L⟩ : Quad).LE (trim (levels n))) :
    m < n^(span L (ceilingAt (pairedProfile (levels n)))) := by
  have hx := paired_bounds hij hj hbad
  have hy := paired_bounds hik hk hbad'
  obtain ⟨hsub,hp,hs,heq⟩ := trim_spec hx ht
  have hcell := same_cell hp hx heq
  have hmax := levels_max (n:=n) (by omega)
  have hu := ceiling_spec hp hs
    ⟨hsub.1.trans hmax.1,hsub.2.1.trans hmax.2.1,
      hsub.2.2.1.trans hmax.2.2.1,hsub.2.2.2.trans hmax.2.2.2⟩
  dsimp only at hu
  rw [hcell] at hu
  apply Exact.upper_of_orders hij hj hbad hik hk hbad' he
  intro h hspan hcut
  obtain ⟨K,hK,hv⟩ := orders (M:=ceilingAt (pairedProfile (levels n))) hp hy (hcell.trans he) hsub
    (hL.trans_le (hl.1.trans hu.1)) hl hu h
  obtain ⟨h20,hstrict⟩ := span_spec hspan hcut
  exact ⟨h20,K,hK,Nat.lt_of_add_lt_add_right (hstrict.trans_le hv)⟩

end Erdos699.Peaks.Eight.Centered
