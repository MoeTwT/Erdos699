module

public import Erdos699.EightNext25Price
public import Erdos699.EightNext25Cost
public import Erdos699.EightNext25Rank
public import Erdos699.EightNext25Adic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The denominator at two, three and five for one common minor

The order at three is paid for by a fixed contribution G in millionths
of the product of order and total multiplicity. Only the terms at two and
five depend on the row under consideration.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Hk.Next25
open Real Nine Slots Polynomial FourPoint FourPoint.Local
set_option maxHeartbeats 3500000
set_option Elab.async false
set_option exponentiation.threshold 1000000000

theorem denominator_price25 {x y z k H G n R : ℕ} {w : Quad} {P : ℚ[X]}
    {m : Fin 4 → ℕ} {col : Fin (k*R) ↪ Fin (k*R+2)}
    (hin : JointSlots.Input n w) (hk : 0 < k) (hR : 0 < R) (hlog : (H:ℝ)*R ≤ log n)
    (hm : 0 < m 0) (h₀ : m 0 = x*R) (h₁ : m 1 = y*R) (h₂ : m 2 = z*R) (h₃ : m 3 = 0)
    (hM : k ≤ y+z) (hg : (y+z-k)*1098612289 ≤ G*10000000)
    (hp : ∀ i, (X-C (t25 i))^(m i) ∣ P-C (target25 n w i))
    (hq : ((hankel (denominator t25 m) P (k*R)).submatrix id col).det ≠ 0)
    (hs : ((hankel (denominator t25 m) P (k*R)).submatrix id col).det.den.primeFactors
      ⊆ {2,3,5}) :
    let q := ((hankel (denominator t25 m) P (k*R)).submatrix id col).det
    1000000000 * log (q.den:ℝ) ≤ (k:ℝ)*R*R *
      ((price25 (x+z) (x+y) k H (levels n).a (levels n).c:ℝ) + (G:ℝ)*10000000) := by
  intro q
  have hn : 0 < n := lt_of_lt_of_le (by decide) hin.hn14
  have hc₀ : target25 n w 0 = 0 := by simp [target25,shifts25]
  have hi (i : Fin 4) : Bound 3 0 (target25 n w i) := by
    right
    rw [target25,padicValRat.of_nat]
    exact Int.natCast_nonneg _
  have hv₂ := minor_two hin hm h₃ hc₀ rfl rfl hp hq
  have hv₅ := minor_five hin hm h₃ hc₀ rfl rfl hp hq
  have h23 : m 1 + m 2 = (y+z)*R := by rw [h₁,h₂,add_mul]
  have hv₃ := denominator_three hm h₃ hc₀ hi hp col
    (show k*R ≤ m 1 + m 2 by rw [h23]; exact Nat.mul_le_mul_right _ hM)
  rw [h23] at hv₃
  have h3 := cost_three (q:=q) hM hg hv₃
  rw [show m 0 + m 2 = (x+z)*R by rw [h₀,h₂,add_mul]] at hv₂
  rw [show m 0 + m 1 = (x+y)*R by rw [h₀,h₁,add_mul]] at hv₅
  have h2 := cost_prime (q:=q) (p:=2) (e:=7) (I:=x+z) (L:=4852030260) (U:=4852030267)
    hn (by decide) hk hR hlog (by decide)
    (by push_cast; linarith only [Six2061.log_two_bounds.1])
    (by push_cast; linarith only [Six2061.log_two_bounds.2]) hv₂
  have h5 := cost_prime (q:=q) (p:=5) (e:=3) (I:=x+y) (L:=4828313736) (U:=4828313739)
    hn (by decide) hk hR hlog (by decide)
    (by push_cast; linarith only [log_five_bounds.1])
    (by push_cast; linarith only [log_five_bounds.2]) hv₅
  have he := add_le_add (add_le_add h2 h3) h5
  simp only [Nat.cast_ofNat, ← mul_add] at he
  rw [log_den25 (q:=q) hs, price25, Nat.cast_add, add_right_comm
    ((Six2061.peak _ _):ℝ) ((Six2061.peak _ _):ℝ) ((G:ℝ)*10000000)]
  exact he

end Erdos699.Peaks.Eight.Hk.Next25
