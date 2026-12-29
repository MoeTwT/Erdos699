module

public import Erdos699.ExactOrders
public import Erdos699.EightTransfer
import all Erdos699.EightTransfer

/-!
# An integer budget with no extra interpolation orders

Dropping the three rounding orders costs at most 3L in value. At each
prime we can now reserve two Taylor coefficients and still use the
shorter interpolation space with r = h + 2.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Exact
open Nine Transfer

set_option maxHeartbeats 3000000

def coarse (L : ℕ) := max 20 ((3675000+3*L)/(12600+bonus L)+1)

/-- An upper bound on the donating coordinates can depend on the cell. -/
theorem four_bounded {x y : Quad} {L T O G M : ℕ} (hM : 0 < M)
    (ho : O ≤ min x.a y.a + min x.b y.b + min x.c y.c + min x.d y.d)
    (hs : T ≤ x.sum) (ht : T ≤ y.sum)
    (hg : M*G ≤ (M-L)*O + L*T)
    (hl : (⟨L,L,L,L⟩ : Quad).LE x) (hu : x.LE ⟨M,M,M,M⟩) (h : ℕ) :
    ∃ K : ℕ → ℕ, K 2 + K 3 + K 5 + K 7 ≤ 4*h ∧
      G*h ≤ min (K 2*x.a) (h*y.a) + min (K 3*x.b) (h*y.b) +
        min (K 5*x.c) (h*y.c) + min (K 7*x.d) (h*y.d) + 3*L := by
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
  obtain ⟨k,hk,hv⟩ := OrderTransfer.exact_budget Finset.univ (Transfer.entries x) (Transfer.entries y)
    h hM hL (fun i _ _ => upper i) (fun i _ _ => lower i)
  rw [Fin.sum_univ_four, Finset.card_univ, Fintype.card_fin] at hk
  let K (p : ℕ) := if p = 2 then k 0 else if p = 3 then k 1 else if p = 5 then k 2 else k 3
  refine ⟨K,?_,?_⟩
  · change k 0 + k 1 + k 2 + k 3 ≤ 4*h
    omega
  · simp only [Fin.sum_univ_four] at hv
    change h*((M-L)*(min x.a y.a + min x.b y.b + min x.c y.c + min x.d y.d) +
      L*min (x.a+x.b+x.c+x.d) (y.a+y.b+y.c+y.d)) ≤
      M*(min (K 2*x.a) (h*y.a) + min (K 3*x.b) (h*y.b) +
        min (K 5*x.c) (h*y.c) + min (K 7*x.d) (h*y.d) + 3*L) at hv
    refine Nat.le_of_mul_le_mul_left ?_ hM
    refine le_trans ?_ (le_trans (Nat.mul_le_mul_left h (Nat.add_le_add
      (Nat.mul_le_mul_left (M-L) ho) (Nat.mul_le_mul_left L (le_min hs ht)))) hv)
    rw [← mul_assoc, mul_comm _ h]
    exact Nat.mul_le_mul_left h hg

theorem four_exact {x y : Quad} {L T O G : ℕ}
    (ho : O ≤ min x.a y.a + min x.b y.b + min x.c y.c + min x.d y.d)
    (hs : T ≤ x.sum) (ht : T ≤ y.sum)
    (hg : 1000000*G ≤ (1000000-L)*O + L*T)
    (hl : (⟨L,L,L,L⟩ : Quad).LE x) (hu : x.LE ⟨999999,999999,999999,999999⟩) (h : ℕ) :
    ∃ K : ℕ → ℕ, K 2 + K 3 + K 5 + K 7 ≤ 4*h ∧
      G*h ≤ min (K 2*x.a) (h*y.a) + min (K 3*x.b) (h*y.b) +
        min (K 5*x.c) (h*y.c) + min (K 7*x.d) (h*y.d) + 3*L := by
  apply four_bounded (M:=1000000) (by decide) ho hs ht hg hl _ h
  simp only [Quad.LE] at hu ⊢
  omega

theorem orders {x y : Quad} {L : ℕ} (hx : pairedBounds x) (hy : pairedBounds y)
    (he : pairedProfile x = pairedProfile y)
    (hl : (⟨L,L,L,L⟩ : Quad).LE x) (hu : x.LE ⟨999999,999999,999999,999999⟩) (h : ℕ) :
    ∃ K : ℕ → ℕ, K 2 + K 3 + K 5 + K 7 ≤ 4*h ∧
      (2350000+bonus L)*h ≤ min (K 2*x.a) (h*y.a) + min (K 3*x.b) (h*y.b) +
        min (K 5*x.c) (h*y.c) + min (K 7*x.d) (h*y.d) + 3*L := by
  refine four_exact (paired_overlap hx hy he) hx.1 hy.1 ?_ hl hu h
  simp only [Quad.LE] at hl hu
  unfold bonus
  omega

theorem coarse_budget {L h : ℕ} (hs : coarse L ≤ h) :
    41*(h+2) + 1000000*(2*(h+2)+28*(h+2)/83-1) + 3*L < (2350000+bonus L)*h := by
  have he : 3675000+3*L < (12600+bonus L)*h := by
    rw [mul_comm (12600+bonus L)]
    exact (Nat.div_lt_iff_lt_mul (by omega : 0 < 12600+bonus L)).mp
      (Nat.lt_of_succ_le ((le_max_right _ _).trans hs))
  rw [add_mul] at he ⊢
  omega

theorem coarse_le (L : ℕ) : coarse L ≤ 394 := by
  unfold coarse bonus
  have hw : (3675000+3*L)/(12600+120584*L/1000000) < 394 :=
    (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
  omega

/-- Decrease a proven threshold while the immediately preceding case
passes the test. The predicate itself need not be monotone. -/
def retreat (test : ℕ → Bool) : ℕ → ℕ → ℕ
  | 0, b => b
  | f+1, b => if test (b-1) then retreat test f (b-1) else b

theorem retreat_spec {test : ℕ → Bool} {b : ℕ} (h : ∀ x ≥ b, test x = true) (f : ℕ) :
    retreat test f b ≤ b ∧ ∀ x ≥ retreat test f b, test x = true := by
  induction f generalizing b with
  | zero => exact ⟨le_rfl,h⟩
  | succ f ih =>
    rw [retreat]
    split
    · rename_i ht
      have step : ∀ x ≥ b-1, test x = true := by
        intro x hx
        rcases lt_or_ge x b with he|he
        · rwa [show x = b-1 by omega]
        · exact h _ he
      exact ⟨(ih step).1.trans (Nat.sub_le _ _),(ih step).2⟩
    · exact ⟨le_rfl,h⟩

/-- Keep the integer division in the degree of the middle polynomial. -/
def enough (L h : ℕ) := decide (20 ≤ h ∧
  41*(h+2) + 1000000*(2*(h+2)+28*(h+2)/83-1) + 3*L < (2350000+bonus L)*h)

def span (L : ℕ) := retreat (enough L) 12 (coarse L)

theorem span_spec (L : ℕ) : span L ≤ 394 ∧ ∀ h ≥ span L, 20 ≤ h ∧
    41*(h+2) + 1000000*(2*(h+2)+28*(h+2)/83-1) + 3*L < (2350000+bonus L)*h := by
  have h : ∀ x ≥ coarse L, enough L x = true :=
    fun _ hx => decide_eq_true ⟨(le_max_left _ _).trans hx,coarse_budget hx⟩
  have hret := retreat_spec h 12
  exact ⟨hret.1.trans (coarse_le L),fun x hx => of_decide_eq_true (hret.2 x hx)⟩

end Erdos699.Peaks.Eight.Exact
