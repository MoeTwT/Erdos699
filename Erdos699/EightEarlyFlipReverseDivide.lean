module

public import Erdos699.EightEarlyFlipReverseGain
import all Erdos699.EightEarlyAPDivide
public import Erdos699.EightEarlyFlipReverseFactor

/-!
# Simultaneous divisibility of the two adjacent forms
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.AP.Interval.Reverse
open Erdos699.Seven.Four Erdos699.Seven.Analytic
set_option Elab.async false
set_option maxHeartbeats 1800000

private theorem divide {x y z t e i j : ℕ} {p q M N : ℤ} (hz : 0 < z) (hzy : z ≤ y)
    (hi : x ≤ i) (hi' : i ≤ x+1) (hij : i+j=x+y)
    (h1 : (p:ℚ) = (F (half (x+y-z)) (half (z-1)) i).eval (((M:ℚ)-1)/4))
    (h2 : (q:ℚ) = (N:ℚ) * (F (half (z-1)) (half (x+y-z)) j).eval (((M:ℚ)-1)/4))
    (ht : t.Prime) (ht0 : 180 < t) (he : 0 < e)
    (hc : reverse x y z (t^e) = 1) (hn : ¬t^e ∣ x+1) :
    (t:ℤ) ∣ p ∧ (t:ℤ) ∣ q := by
  have hod : t^e%2=1 := Nat.odd_iff.mp ((ht.odd_of_ne_two (by omega)).pow)
  have hQ := one_lt_pow₀ ht.one_lt he.ne'
  have hv (k : ℕ) := residue (i:=k) hQ hod hz hzy hc hn
  have hp := Nat.prime_iff_prime_int.mp ht
  constructor
  · obtain ⟨a,b,ha,hb,hl⟩ := hv i (by omega)
    obtain ⟨u,hu,hu'⟩ := scaled_eval ht hod hQ ha hb hl M
    rw [← h1] at hu'
    have h : u = 4^i * p := by exact_mod_cast hu'
    rw [h] at hu
    exact (hp.dvd_or_dvd hu).resolve_left (odd_four ht ht0 i)
  · obtain ⟨a,b,ha,hb,hl⟩ := hv j (by omega)
    obtain ⟨u,hu,hu'⟩ := scaled_other ht hod hQ ha hb hl M
    have h : N*u = 4^j * q := by
      have ht' : (N:ℚ)*u = 4^j*(q:ℚ) := by rw [hu',h2];ring
      exact_mod_cast ht'
    have hd := dvd_mul_of_dvd_right hu N
    rw [h] at hd
    exact (hp.dvd_or_dvd hd).resolve_left (odd_four ht ht0 j)

theorem lower {x y z G r i j a : ℕ} {p q M N c d : ℤ} (hb : Bound x y z G) (hzy : z ≤ y) (hr : 75500 ≤ r)
    (hi : x*r ≤ i) (hi' : i ≤ x*r+1) (hij : i+j=(x+y)*r)
    (h1 : (p:ℚ) = (F (half ((x+y-z)*r)) (half (z*r-1)) i).eval (((M:ℚ)-1)/4))
    (h2 : (q:ℚ) = (N:ℚ) * (F (half (z*r-1)) (half ((x+y-z)*r)) j).eval (((M:ℚ)-1)/4))
    (hne : d*q-c*p ≠ 0) (ha : a ∣ (d*q-c*p).natAbs)
    (hs : ∀ t : ℕ, t.Prime → 180 < t → ¬t ∣ a) :
    a * G^r ≤ (d*q-c*p).natAbs := by
  let f := reverse (x*r) (y*r) (z*r)
  have hR : 0 < r := by omega
  have hZ := Nat.mul_pos hb.2.2.1 hR
  have hS := Nat.mul_le_mul_right r hb.2.2.2.1
  have hU := Nat.mul_le_mul_right r (show 2 ≤ 2*(x+y+z) by have := hb.1;omega)
  have hf : ∀ l : ℕ, f l ≤ if l ≤ 2*(x+y+z)*r then 1 else 0 := by
    intro l
    unfold f reverse
    split
    next h =>
      rw [ite_eq_left]
      by_contra! h'
      rw [Nat.div_eq_of_lt (show 2*(x*r+y*r-z*r) < l by
        rw [Nat.mul_assoc 2,add_mul,add_mul] at h'
        omega),
        Nat.div_eq_of_lt (show 2*(z*r) < l by
          rw [Nat.mul_assoc 2,add_mul,add_mul] at h'
          omega)] at h
      exact (Nat.not_succ_le_zero _) h
    · exact Nat.zero_le _
  have hz := Int.natAbs_pos.mpr hne
  have hd : pack (2*(x+y+z)*r) f * a ∣ charge (2*(x+y+z)) x r * (d*q-c*p).natAbs := by
    apply mass_dvd (B:=1080) (u:=r/3+1) (y:=x*r+1) (by omega) (by omega) (by omega)
      (by omega) (by omega) hz ha (fun t ht h => hs t ht (by omega)) hf
    intro t e ht ht0 he _ hc hn
    rw [Nat.sub_mul,add_mul] at h1 h2
    rw [add_mul] at hij
    have h := divide hZ (Nat.mul_le_mul_right r hzy) hi hi' hij h1 h2 ht (by omega) he hc hn
    have hh := dvd_sub (dvd_mul_of_dvd_right h.2 d) (dvd_mul_of_dvd_right h.1 c)
    simpa using Int.natAbs_dvd_natAbs.mpr hh
  apply Nat.le_of_mul_le_mul_left _ (charge_pos (2*(x+y+z)) x r)
  rw [mul_comm a,← mul_assoc]
  exact (Nat.mul_le_mul_right a (gain hb hr)).trans
    (Nat.le_of_dvd (Nat.mul_pos (charge_pos _ _ _) hz) hd)

end Erdos699.Peaks.Eight.AP.Interval.Reverse
