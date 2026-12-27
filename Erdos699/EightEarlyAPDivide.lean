module

public import Erdos699.EightEarlyAPFactor
public import Erdos699.EightEarlyAPGain

/-!
# A lower bound for a nonzero integer combination of the two forms
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.AP.Interval
open Erdos699.Seven.Four Erdos699.Seven.Analytic
set_option Elab.async false
set_option maxHeartbeats 1600000

private theorem odd_four {t : ℕ} (hp : t.Prime) (ht : 180 < t) (i : ℕ) :
    ¬(t:ℤ) ∣ 4^i := by
  intro h
  have hd : t ∣ 4^i := by exact_mod_cast h
  exact (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 4) (by omega : 4 < t)) (hp.dvd_of_dvd_pow hd)

private theorem divide {r t e i j : ℕ} {p q Y y : ℤ} (hr : 0 < r)
    (hi : 60*r ≤ i) (hi' : i ≤ 60*r+1) (hij : i+j=180*r)
    (h1 : (p:ℚ) = (F (half (180*r+1)) (-half 1) i).eval (((Y:ℚ)-1)/4))
    (h2 : (q:ℚ) = (y:ℚ) * (F (-half 1) (half (180*r+1)) j).eval (((Y:ℚ)-1)/4))
    (ht : t.Prime) (ht0 : 180 < t) (he : 0 < e) (_hQ : 2*r < t^e)
    (hc : doubleCarry (60*r) (120*r) (180*r) (t^e) = 1) (hn : ¬t^e ∣ 60*r+1) :
    (t:ℤ) ∣ p ∧ (t:ℤ) ∣ q := by
  have hod : t^e%2=1 := Nat.odd_iff.mp ((ht.odd_of_ne_two (by omega)).pow)
  have hQ' := one_lt_pow₀ ht.one_lt he.ne'
  have hc' : doubleCarry (60*r) (2*(60*r)) (3*(60*r)) (t^e) = 1 := by
    rw [show 2*(60*r) = 120*r by omega,show 3*(60*r) = 180*r by omega]
    exact hc
  have hv (k : ℕ) := residue (i:=k) (A:=180*r+1) (D:=1) hQ' hod le_rfl (by omega) (by omega) hc' hn
  have hp := Nat.prime_iff_prime_int.mp ht
  constructor
  · obtain ⟨a,b,ha,hb,h0,hA,hD,hl⟩ := hv i (by omega)
    obtain ⟨x,hx,hx'⟩ := scaled_eval ht le_rfl ha hb h0 hA hD hl Y
    rw [← h1] at hx'
    have h : x = 4^i * p := by exact_mod_cast hx'
    rw [h] at hx
    exact (hp.dvd_or_dvd hx).resolve_left (odd_four ht ht0 i)
  · obtain ⟨a,b,ha,hb,h0,hA,hD,hl⟩ := hv j (by omega)
    obtain ⟨x,hx,hx'⟩ := scaled_other ht le_rfl ha hb h0 hA hD hl Y
    have h : y*x = 4^j * q := by
      have hz : (y:ℚ)*x = 4^j*(q:ℚ) := by rw [hx',h2];ring
      exact_mod_cast hz
    have hd := dvd_mul_of_dvd_right hx y
    rw [h] at hd
    exact (hp.dvd_or_dvd hd).resolve_left (odd_four ht ht0 j)

theorem lower {r i j a : ℕ} {p q Y y c d : ℤ} (hr : 77155 ≤ r)
    (hi : 60*r ≤ i) (hi' : i ≤ 60*r+1) (hij : i+j=180*r)
    (h1 : (p:ℚ) = (F (half (180*r+1)) (-half 1) i).eval (((Y:ℚ)-1)/4))
    (h2 : (q:ℚ) = (y:ℚ) * (F (-half 1) (half (180*r+1)) j).eval (((Y:ℚ)-1)/4))
    (hne : d*q-c*p ≠ 0)
    (ha : a ∣ (d*q-c*p).natAbs)
    (hs : ∀ t : ℕ, t.Prime → 180 < t → ¬t ∣ a) :
    a * 800000^r ≤ (d*q-c*p).natAbs := by
  let f := doubleCarry (60*r) (120*r) (180*r)
  have hf : ∀ l : ℕ, f l ≤ if l ≤ 360*r then 1 else 0 := by
    intro l
    unfold f doubleCarry
    split
    next h =>
      rw [ite_eq_left]
      by_contra! h'
      rw [Nat.div_eq_of_lt (show 60*r+120*r+180*r < l by omega)] at h
      exact (Nat.not_succ_le_zero _) h
    · exact Nat.zero_le _
  have hz := Int.natAbs_pos.mpr hne
  have hd : pack (360*r) f * a ∣ fee r * (d*q-c*p).natAbs := by
    apply mass_dvd (B:=180) (u:=2*r) (y:=60*r+1) (by omega) (by omega) (by omega)
      (by omega) (by omega) hz ha hs hf
    intro t e ht ht0 he hQ hc hn
    have h := divide (by omega) hi hi' hij h1 h2 ht ht0 he hQ hc hn
    have hh := dvd_sub (dvd_mul_of_dvd_right h.2 d) (dvd_mul_of_dvd_right h.1 c)
    simpa using Int.natAbs_dvd_natAbs.mpr hh
  apply Nat.le_of_mul_le_mul_left _ (fee_pos r)
  rw [mul_comm a,← mul_assoc]
  exact (Nat.mul_le_mul_right a (gain hr)).trans (Nat.le_of_dvd (Nat.mul_pos (fee_pos r) hz) hd)

end Erdos699.Peaks.Eight.AP.Interval
