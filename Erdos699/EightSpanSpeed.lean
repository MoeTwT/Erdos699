module

public import Erdos699.EightSpanBudget
import all Erdos699.EightProfileSpeed
import all Erdos699.EightGrowth

/-!
# A faster lower gap from the same surplus

The two trimmed rows already satisfy the profile estimate. Adding d
to both arguments increases min(13x,16y) by at least 13d, so each
two-prime product receives the extra exponent 26d.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Span
open Slots Nine ProfileCover ProfileSpeed.Refined

set_option Elab.async false
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 1000000000

def speed (t : Cell) := ProfileSpeed.speed (reconstructed t) + 8*extra t

private def mixed (x y : Quad) : Quad :=
  ⟨ProfileSpeed.rate x.a y.a, ProfileSpeed.rate x.b y.b,
    ProfileSpeed.rate x.c y.c, ProfileSpeed.rate x.d y.d⟩

private theorem lifted {x y z w : Quad} {t : Cell}
    (hz : pairedBounds z) (hw : pairedBounds w)
    (he : pairedProfile z = t) (he' : pairedProfile w = t)
    (hx : (raise z (extra t)).LE x) (hy : (raise w (extra t)).LE y) :
    speed t * 13 ≤ 4 * pair (mixed x y) := by
  have h₀ := ProfileSpeed.pair_bound hz hw (he.trans he'.symm)
  rw [he] at h₀
  let d := extra t
  have move {a b c e : ℕ} (h : a+d ≤ c) (k : b+d ≤ e) :
      ProfileSpeed.rate a b + 13*d ≤ ProfileSpeed.rate c e := by
    unfold ProfileSpeed.rate
    omega
  have h₁ : (raise (mixed z w) (13*d)).LE (mixed x y) :=
    ⟨move hx.1 hy.1,move hx.2.1 hy.2.1,move hx.2.2.1 hy.2.2.1,move hx.2.2.2 hy.2.2.2⟩
  have h₂ : 4*pair (mixed z w) + 104*d ≤ 4*pair (mixed x y) := by
    generalize mixed z w = a, mixed x y = b at *
    simp only [Quad.LE,raise] at h₁
    have hp : pair a + 26*d ≤ pair b := by
      simp only [pair, ← Nat.add_max_add_right]
      refine max_le_max (max_le_max ?_ ?_) (max_le_max (max_le_max ?_ ?_) (max_le_max ?_ ?_))
      all_goals omega
    omega
  have h₃ : ProfileSpeed.speed (reconstructed t)*13 ≤ 4 * pair (mixed z w) := by
    simpa only [pair,mixed,Nat.mul_max_mul_left] using h₀
  unfold speed
  change (ProfileSpeed.speed (reconstructed t) + 8*d) * 13 ≤ _
  omega

theorem separation {n m j k : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hik : 8 < k) (hk : k ≤ m/2)
    (hbad' : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (m.choose 8) (m.choose k))
    (hlt : n < m) (he : pairedProfile (levels n) = pairedProfile (levels m)) :
    n ^ speed (pairedProfile (levels n)) ≤ m^4000004 := by
  have hn := large hij hj hbad
  have hn' : 0 < n := by clear * - hij hj; omega
  have hnm := Affine.separation hij hj hbad hik hk hbad' hlt he
  let w := fun p => ProfileSpeed.rate (low 9 1000000 n p) (low 9 1000000 m p)
  have step (r : ℕ) (hr : r ∈ indices 8) :
      n ^ w r ≤ commonPower m n r ^ 13000000 := by
    unfold w ProfileSpeed.rate
    rw [min_comm]
    exact common_lower (Finset.mem_filter.mp hr).2.pos hn' hnm le_rfl
  have ht := ProfileSpeed.factor (by decide : 0 < 2) (by decide : 14 ≤ 2^4) (hn.trans hlt.le)
  have pair_step (p q : ℕ) (hp : p ∈ indices 8) (hq : q ∈ indices 8) (hne : p ≠ q) :
      n^(4*(w p+w q)) ≤ (m^4000004)^13 := by
    have hprod := Nat.mul_le_mul (step p hp) (step q hq)
    rw [← pow_add, ← mul_pow] at hprod
    have hh := Affine.product_le hij hj hbad hik hk hbad' hlt hp hq hne
    unfold commonPower at hprod
    rw [min_comm (depth m 9 p), min_comm (depth m 9 q)] at hprod
    have h1 : (14*m)^1000000 ≤ m^1000001 := by
      rw [mul_pow, pow_succ m 1000000, Nat.mul_comm (m^1000000)]
      exact Nat.mul_le_mul_right _ ht
    calc
      _ = (n^(w p+w q))^4 := by rw [← pow_mul, Nat.mul_comm]
      _ ≤ ((14*m)^13000000)^4 := Nat.pow_le_pow_left
            (hprod.trans (Nat.pow_le_pow_left hh _)) _
      _ = ((14*m)^1000000)^52 := by rw [← pow_mul, ← pow_mul]
      _ ≤ (m^1000001)^52 := Nat.pow_le_pow_left h1 _
      _ = _ := by rw [← pow_mul, ← pow_mul]
  obtain ⟨hx,hz,hen,_⟩ := window hij hj hbad
  obtain ⟨hy,hw,hem,_⟩ := window hik hk hbad'
  rw [← he] at hy
  have bound := lifted hz hw hen (hem.trans he.symm) hx hy
  simp only [pair, mixed, ← Nat.mul_max_mul_left] at bound
  apply (Nat.pow_le_pow_iff_left (by decide : 13 ≠ 0)).mp
  rw [← pow_mul]
  refine (Nat.pow_le_pow_right hn' bound).trans ?_
  have liftmax {a b : ℕ} (ha : n^a ≤ (m^4000004)^13) (hb : n^b ≤ (m^4000004)^13) :
      n^max a b ≤ (m^4000004)^13 := by
    rcases le_total a b with h|h
    · rwa [max_eq_right h]
    · rwa [max_eq_left h]
  exact liftmax (liftmax (pair_step 2 3 (by decide) (by decide) (by decide))
    (pair_step 2 5 (by decide) (by decide) (by decide)))
    (liftmax (liftmax (pair_step 2 7 (by decide) (by decide) (by decide))
      (pair_step 3 5 (by decide) (by decide) (by decide)))
      (liftmax (pair_step 3 7 (by decide) (by decide) (by decide))
        (pair_step 5 7 (by decide) (by decide) (by decide))))

end Erdos699.Peaks.Eight.Span
