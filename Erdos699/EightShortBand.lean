module

public import Erdos699.EightShortGap
public import Erdos699.EightShortBandInterp
public import Erdos699.EightShortBudget
public import Erdos699.EightJetSave
import all Erdos699.EightAdaptiveGap
import all Erdos699.EightAbsWronskian
import all Erdos699.EightShortGap

/-!
# Two rows at most in a placement satisfying the band bounds

For 7 ≤ h = floor(log_n m) ≤ 19 the three Taylor coefficients
of orders 0, 1 and 2 have different archimedean bounds. We also
charge the loss of prime powers separately at each order.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.ShortSpan
open Slots Nine Abs Polynomial Adaptive

set_option maxHeartbeats 4000000
set_option exponentiation.threshold 1000000000

private theorem jet_factor {n m p s t i : ℕ} {K : ℕ → ℕ} {A B D : ℤ[X]}
    (hs : s ≤ n) (ht : t ≤ m) (hn : top n 9 p ∣ n-s) (hm : top m 9 p ∣ m-t)
    (hz : ∀ j < K p + i, jet (form A B D t) s j = 0) :
    factor n m K p ∣ (jet (form A B D m) n i).natAbs := by
  let q := factor n m K p
  have hd : q ∣ (n-s)^(K p + i - i) := by
    have hd' : q ∣ (top n 9 p)^(K p) := by
      rw [top, ← pow_mul]
      exact pow_dvd_pow p (min_le_left _ _)
    exact hd'.trans ((pow_dvd_pow_of_dvd hn _).trans (pow_dvd_pow _ (by omega)))
  have he : q ∣ m-t := (pow_dvd_pow p (min_le_right _ _)).trans hm
  have hd' : (q:ℤ) ∣ jet (form A B D t) n i := by
    refine dvd_trans ?_ (jet_shift_dvd hs hz)
    exact_mod_cast hd
  have he' : (q:ℤ) ∣ (m:ℤ) - t := by
    rw [← Nat.cast_sub ht]
    exact_mod_cast he
  change (q:ℤ).natAbs ∣ _
  apply Int.natAbs_dvd_natAbs.mpr
  rw [show jet (form A B D m) n i = jet (form A B D t) n i +
      ((m:ℤ)-t) * (jet B n i + ((m:ℤ)+t)*jet D n i) by rw [jet_form, jet_form]; ring]
  exact dvd_add hd' (dvd_mul_of_dvd_left he' _)


private theorem nonzero {n m e : ℕ} (he : 100000000 ≤ e) (hn : 2^e ≤ n) (hnm : n < m)
    {h : ℕ} (hu : h ≤ 19) {A B D : ℤ[X]}
    (hA : A.natDegree ≤ 2*h+2+(1+h/3)) (hB : B.natDegree ≤ h+1+(1+h/3))
    (hD : D.natDegree ≤ 1+h/3)
    (ha : ∀ j, (A.coeff j).natAbs ≤ 2^100000)
    (hb : ∀ j, (B.coeff j).natAbs ≤ 2^100000)
    (hd : ∀ j, (D.coeff j).natAbs ≤ 2^100000)
    (hne : A ≠ 0 ∨ B ≠ 0 ∨ D ≠ 0)
    (hdiv : (X - C (n:ℤ))^3 ∣ form A B D m) : False := by
  have hpos : 0 < n := (Nat.pow_pos (by decide : 0 < 2)).trans_le hn
  have hH : 100000 < (2:ℕ)^100000 := Nat.lt_two_pow_self
  have hm : (2:ℕ)^100000 < m :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 100000 ≤ e)).trans_lt
      (hn.trans_lt hnm)
  have hs : (((2:ℕ)^100000)^7)^7 < n^(3-1-1) := by
    rw [← pow_mul, ← pow_mul, show 3-1-1 = 1 by decide, pow_one]
    exact (Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega : 100000*7*7 < e)).trans_le hn
  exact AbsWronskian.quadratic_impossible hpos (by omega) hm hs
    ⟨by omega,ha⟩ ⟨by omega,hb⟩ ⟨by omega,hd⟩ hne hdiv

theorem exclude_band {n m j k : ℕ}
    (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hik : 8 < k) (hk : k ≤ m/2)
    (hbad' : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (m.choose 8) (m.choose k))
    (hx : BandBounds (levels n)) (hy : BandBounds (levels m))
    {h : ℕ} (hl : 7 ≤ h) (hu : h ≤ 19) (hlm : n^h ≤ m) (hum : m < n^(h+1)) :
    False := by
  have hn1 : 1 < n := by omega
  have hn := large hij hj hbad
  have hpos := Nat.zero_lt_of_lt hn1
  have hnm : n < m := by
    exact (show n < n^h by
      simpa only [pow_one] using Nat.pow_lt_pow_right hn1 (by omega : 1 < h)).trans_le hlm
  have hp : ∀ a, primeFor a ∈ indices 8 := by decide +kernel
  let s := fun a => n % (primeFor a)^3
  have hs (a : Fin 4) : s a < 8 := (abs_position hij hj hbad (hp a)).1
  let t := fun a => m % (primeFor a)^3
  have ht (a : Fin 4) : t a < 8 := (abs_position hik hk hbad' (hp a)).1
  obtain ⟨A,B,D,hA,hB,hD,ha,hb,hd,hne,hz⟩ := band_interpolate hl hu s t hs ht
  apply nonzero le_rfl hn hnm hu hA hB hD ha hb hd hne
  apply jet_dvd
  intro i hi
  have hupper := height_save_with hn hu (by omega : 1+h/3 ≤ 25) (by decide : 1002 ≤ 10000)
    hum hA hB hD ha hb hd i
  let K := fun p : ℕ => h+2-(if p = 3 then h%3 else 0)-i
  by_contra hnz
  have hfac (p : ℕ) (hp' : p ∈ indices 8) :
      factor n m K p ∣ (jet (form A B D m) n i).natAbs := by
    obtain ⟨a,ha',ha3⟩ : ∃ a : Fin 4, primeFor a = p ∧ (a.val = 1 ↔ p = 3) := by
      rcases four_cases hp' with rfl|rfl|rfl|rfl <;> decide +kernel
    refine jet_factor (Nat.mod_le n (p^3)) (Nat.mod_le m (p^3))
      (abs_position hij hj hbad hp').2 (abs_position hik hk hbad' hp').2 ?_
    intro j hj'
    have hj'' : j < h+2-(if a.val = 1 then h%3 else 0) := by
      rw [if_congr ha3 rfl rfl]
      unfold K at hj'
      split <;> split at hj' <;> omega
    simpa only [s,t,ha'] using hz a j hj''
  have hprod := Nat.le_of_dvd (Int.natAbs_pos.mpr hnz) (product_dvd hfac)
  have fh (p : ℕ) (hp' : 0 < p) := factor_lower K hpos hp' hlm
  have hh := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (fh 2 (by decide)) (fh 3 (by decide))) (fh 5 (by decide))) (fh 7 (by decide))
  rw [← pow_add, ← pow_add, ← pow_add, ← mul_pow, ← mul_pow, ← mul_pow] at hh
  exact hupper.not_ge ((Nat.pow_le_pow_right hpos (band_budget hx hy hl hu hi)).trans
    (hh.trans (Nat.pow_le_pow_left hprod _)))

theorem span_lt_seven {n m j k : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hik : 8 < k) (hk : k ≤ m/2)
    (hbad' : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (m.choose 8) (m.choose k))
    (hx : BandBounds (levels n)) (hy : BandBounds (levels m)) :
    m < n^7 := by
  by_contra! h
  have hn : 1 < n := by omega
  by_cases hlarge : n^20 ≤ m
  · refine exclude_large_span hij hj hbad hik hk hbad' ?_ hlarge
    clear * - hx hy
    unfold BandBounds Quad.sum at hx hy
    omega
  have hl := Nat.le_log_of_pow_le hn h
  have hu : Nat.log n m ≤ 19 := by
    have hle := Nat.pow_log_le_self n (by omega : m ≠ 0)
    by_contra! hlt
    exact hlarge ((Nat.pow_le_pow_right (Nat.zero_lt_of_lt hn) hlt).trans hle)
  exact exclude_band hij hj hbad hik hk hbad' hx hy hl hu
    (Nat.pow_log_le_self n (by omega)) (Nat.lt_pow_succ_log_self hn m)

theorem at_most_two {s : Finset ℕ} {w : Quad}
    (hr : ∀ n ∈ s, residues n 3 = w)
    (hb : ∀ n ∈ s, BandBounds (levels n))
    (hbad : ∀ n ∈ s, ∃ j : ℕ, 8 < j ∧ j ≤ n/2 ∧
      ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j)) :
    s.card ≤ 2 := by
  have hd (n : ℕ) (hn : n ∈ s) : Dense (levels n) := by
    have h := hb n hn
    unfold BandBounds at h
    unfold Dense
    omega
  have hg (n : ℕ) (hn : n ∈ s) (m : ℕ) (hm : m ∈ s) (hlt : n < m) : n^2719 ≤ m^1000 := by
    obtain ⟨j,hij,hj,h₁⟩ := hbad n hn
    obtain ⟨k,hik,hk,h₂⟩ := hbad m hm
    exact (separation hij hj h₁ hik hk h₂ hlt ((hr n hn).trans (hr m hm).symm)
      (hd n hn) (hd m hm)).trans (Nat.pow_le_pow_left (Nat.sub_le _ _) _)
  have hp (n : ℕ) (hn : n ∈ s) : 1 < n := by
    obtain ⟨j,hij,hj,_⟩ := hbad n hn
    omega
  by_contra! hs
  obtain ⟨n,hn,m,hm,h⟩ := span_of_chain (by decide : 0 < 1000)
    (by decide : 7*1000^2 ≤ 2719^2) hs hp hg
  obtain ⟨j,hij,hj,h₁⟩ := hbad n hn
  obtain ⟨k,hik,hk,h₂⟩ := hbad m hm
  exact (span_lt_seven hij hj h₁ hik hk h₂
    (hb n hn) (hb m hm)).not_ge h

end Erdos699.Peaks.Eight.ShortSpan
