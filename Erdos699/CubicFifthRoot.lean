module

public import Erdos699.CubicFifthBase

/-!
# Excluding the last exponent class for the first quintic

For n = 48 T^5 and T ≥ 11 the positive root, in coordinates
W = 9(5j-n+1), lies between two consecutive integers. The signs at
the endpoints are checked by translating T and expanding.
-/

@[expose] public section
namespace Erdos699I3.Quintic
set_option exponentiation.threshold 1024
namespace Root

private def A (n : ℤ) : ℤ := 81*(20*n-95)
private def B (n : ℤ) : ℤ := 729*(60*n^2-320*n+385)
private def C (n : ℤ) : ℤ := 6561*(80*n^3-620*n^2+1500*n-960)
private def D (n : ℤ) : ℤ := 59049*(48*n^4-496*n^3+1600*n^2-1904*n+752)
private def H (n w : ℤ) : ℤ :=
  -w^5+135*w^4+A n*w^3+B n*w^2+C n*w+D n
private def Q (t : ℤ) : ℤ := 432*t^4+144*t^3+60*t^2+16*t+27

private lemma identity (n j : ℤ) : H n (9*(5*j-n+1)) = 59049*F n j := by
  unfold H A B C D F
  ring

private lemma negative {n v : ℤ} (hv : 0 ≤ v) (hn : v+6 ≤ n) : 0 < H n (-9*v) := by
  obtain ⟨u,hu,he⟩ : ∃ u : ℤ, 0 ≤ u ∧ n = u+v+6 := ⟨n-v-6, by omega, by omega⟩
  rw [he]
  unfold H A B C D
  ring_nf
  positivity

private lemma compare {n x y : ℤ} (hn : 100 ≤ n) (hx : 0 < x) (h : x ≤ y) :
    x^5*H n y ≤ y^5*H n x := by
  have hy : 0 < y := by omega
  have hc : 0 ≤ A n ∧ 0 ≤ B n ∧ 0 ≤ C n ∧ 0 ≤ D n := by
    obtain ⟨u,hu,he⟩ : ∃ u : ℤ, 0 ≤ u ∧ n = u+100 := ⟨n-100, by omega, by omega⟩
    rw [he]
    unfold A B C D
    constructor
    · ring_nf; positivity
    constructor
    · ring_nf; positivity
    constructor <;> ring_nf <;> positivity
  obtain ⟨ha,hb,hc,hd⟩ := hc
  have he : y^5*H n x - x^5*H n y = (y-x) * (
      135*x^4*y^4 + A n*x^3*y^3*(x+y) + B n*x^2*y^2*(x^2+x*y+y^2) +
      C n*x*y*(x^3+x^2*y+x*y^2+y^3) + D n*(x^4+x^3*y+x^2*y^2+x*y^3+y^4)) := by
    unfold H
    ring
  apply sub_nonneg.mp
  rw [he]
  exact mul_nonneg (sub_nonneg.mpr h) (by positivity)

set_option maxHeartbeats 2000000 in
private lemma low {t : ℤ} (ht : 11 ≤ t) : 0 < H (48*t^5) (Q t - 1) := by
  obtain ⟨u,hu,he⟩ : ∃ u : ℤ, 0 ≤ u ∧ t = u+11 := ⟨t-11, by omega, by omega⟩
  rw [he]
  unfold H A B C D Q
  ring_nf
  positivity

set_option maxHeartbeats 2000000 in
private lemma high {t : ℤ} (ht : 11 ≤ t) : H (48*t^5) (Q t) < 0 := by
  obtain ⟨u,hu,he⟩ : ∃ u : ℤ, 0 ≤ u ∧ t = u+1 := ⟨t-1, by omega, by omega⟩
  rw [he]
  apply neg_pos.mp
  unfold H A B C D Q
  ring_nf
  positivity

theorem no_root {t n j : ℤ} (ht : 11 ≤ t) (hj : 3 < j) (he : n = 48*t^5) :
    F n j ≠ 0 := by
  intro hf
  let w := 9*(5*j-n+1)
  have hw : H n w = 0 := by unfold w; rw [identity, hf, mul_zero]
  have hw0 : 0 < w := by
    by_contra! h
    have hh := negative (v := n-5*j-1) (by unfold w at h; omega) (by omega : n-5*j-1+6 ≤ n)
    rw [show -9*(n-5*j-1)=w by unfold w; ring, hw] at hh
    exact lt_irrefl _ hh
  have hn : 100 ≤ n := by have := pow_le_pow_left₀ (by decide : (0:ℤ) ≤ 11) ht 5; omega
  have ht' : 0 < t := by omega
  have hq : 0 < Q t := by unfold Q; positivity
  by_cases h : w ≤ Q t-1
  · have hl := low ht
    rw [← he] at hl
    have hc := compare hn hw0 h
    rw [hw, mul_zero] at hc
    exact (not_lt_of_ge hc) (mul_pos (by positivity) hl)
  · have hh := high ht
    rw [← he] at hh
    have hc := compare hn hq (show Q t ≤ w by omega)
    rw [hw, mul_zero] at hc
    exact (not_lt_of_ge hc) (mul_neg_of_pos_of_neg (by positivity) hh)

end Root

/-- The only exponent class left over by the auxiliary moduli. -/
theorem F_last {n j h : ℕ} (hj : 3 < j) (he : n = 2^h * 3)
    (hh : h ≡ 2494 [MOD 2500]) : F n j ≠ 0 := by
  have hk : h = 4 + 5*(498 + 500*(h/2500)) := by unfold Nat.ModEq at hh; omega
  let t := (2:ℕ)^(498+500*(h/2500))
  have ht : 11 ≤ t := (show 11 ≤ (2:ℕ)^4 by decide).trans
    (Nat.pow_le_pow_right (by decide) (by omega))
  have hn : n = 48*t^5 := by
    unfold t
    rw [he]
    conv_lhs => rw [hk]
    rw [pow_add, pow_mul']
    ring
  exact Root.no_root (t := t) (by omega) (by omega) (by exact_mod_cast hn)

end Erdos699I3.Quintic
