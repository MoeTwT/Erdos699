module

public import Erdos699.EightThreeInterp
public import Erdos699.EightThreeHeight
public import Erdos699.EightThreeLower
public import Erdos699.EightShortBand
import all Erdos699.EightShortBand
import all Erdos699.EightAdaptiveGap

/-!
# A ten-power span from the common subset bounds

No equality between the placements of the two rows is needed.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.ShortSpan
open Slots Nine Abs Polynomial Adaptive

set_option maxHeartbeats 2100000
set_option exponentiation.threshold 1000000000

private theorem factor_min {n m l : ℕ} (K : ℕ → ℕ) (hl : 0 < l) :
    min (n^(K l * low 9 1000000 n l)) (m^(low 9 1000000 m l)) ≤
      (factor n m K l)^1000000 := by
  unfold Adaptive.factor
  rcases le_total (depth n 9 l * K l) (depth m 9 l) with w|w
  · rw [min_eq_left w, pow_mul l, ← pow_mul (l ^ depth n 9 l),
      Nat.mul_comm (K l) 1000000, pow_mul (l ^ depth n 9 l)]
    refine (min_le_left _ _).trans ?_
    rw [Nat.mul_comm (K l), pow_mul]
    exact Nat.pow_le_pow_left (low_pow _ _ _ hl) _
  · rw [min_eq_right w]
    exact (min_le_right _ _).trans (low_pow _ _ _ hl)

theorem span_lt_of_envelope {n m j k : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hik : 8 < k) (hk : k ≤ m/2)
    (hbad' : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (m.choose 8) (m.choose k))
    (hx : ThreeBounds (levels n)) (hy : ThreeBounds (levels m)) : m < n^10 := by
  by_contra! hfar
  have hn1 : 1 < n := by omega
  have hn := large hij hj hbad
  have hpos := Nat.zero_lt_of_lt hn1
  let h := Nat.log n m
  have hl : 10 ≤ h := Nat.le_log_of_pow_le hn1 hfar
  have hlm : n^h ≤ m := Nat.pow_log_le_self _ (by omega)
  have hum : m ≤ n^(h+1) := (Nat.lt_pow_succ_log_self hn1 m).le
  obtain ⟨p,q,d,hw⟩ := Three.schedule hl
  have hp : ∀ a, primeFor a ∈ indices 8 := by decide +kernel
  let s := fun a => n % (primeFor a)^3
  have hs (a : Fin 4) : s a < 8 := (abs_position hij hj hbad (hp a)).1
  let t := fun a => m % (primeFor a)^3
  have ht (a : Fin 4) : t a < 8 := (abs_position hik hk hbad' (hp a)).1
  obtain ⟨A,B,D,hA,hB,hD,ha,hb,hd,hne,hz⟩ := Three.interpolate hw s t hs ht
  apply Three.impossible hw hn hlm hA hB hD ha hb hd hne
  apply jet_dvd
  intro i hi
  have hupper := Three.height hw le_rfl hn hlm hum hi hA hB hD ha hb hd
  let K := fun l : ℕ => Three.order p q l-i
  by_contra hnz
  have hfac (l : ℕ) (hl' : l ∈ indices 8) :
      factor n m K l ∣ (jet (form A B D m) n i).natAbs := by
    obtain ⟨a,ha'⟩ : ∃ a : Fin 4, primeFor a = l := by
      rcases four_cases hl' with rfl|rfl|rfl|rfl <;> decide +kernel
    refine jet_factor (Nat.mod_le n (l^3)) (Nat.mod_le m (l^3))
      (abs_position hij hj hbad hl').2 (abs_position hik hk hbad' hl').2 ?_
    have he : K l + i = Three.order p q l := by
      have := hw.bounds
      unfold K Three.order
      split <;> omega
    rw [he]
    simpa only [s,t,ha'] using hz a
  have hprod := Nat.le_of_dvd (Int.natAbs_pos.mpr hnz) (product_dvd hfac)
  have fh (l : ℕ) (hl' : 0 < l) := factor_min (n:=n) (m:=m) K hl'
  have hh := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (fh 2 (by decide)) (fh 3 (by decide))) (fh 5 (by decide))) (fh 7 (by decide))
  rw [← mul_pow, ← mul_pow, ← mul_pow] at hh
  exact hupper.not_ge ((Three.lower hpos hlm hum hw hi hx hy).trans
    (hh.trans (Nat.pow_le_pow_left hprod _)))

end Erdos699.Peaks.Eight.ShortSpan
