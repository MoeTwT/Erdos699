module

public import Erdos699.EightMidCharacter
import all Erdos699.EightMidCharacter

/-!
# A character test for the two lower indices in placement 2110

The two gcds against n-1 are coprime. Every prime power of n-1
beyond the small primes occurs in full on one side. In particular
the signs of the two gcds must be opposite.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight

private theorem mid_divisor {n j D : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ q : ℕ, q.Prime ∧ 8 ≤ q ∧ q ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : hasCollision (residues n 3)) (hd : D ∣ n-1)
    (hl : Nat.gcd (n-1) j ∣ D) (hr' : Nat.gcd (n-1) (n-j) ∣ D) : midNegative D := by
  have hm := mid_cofactor (b:=0) (c:=0) (m:=n-1) (repeated_congruence hij hj hbad hr) (by simp)
  obtain ⟨a,ha⟩ := hd
  have ha0 : a ≠ 0 := by rintro rfl; rw [mul_zero] at ha; omega
  rw [ha] at hm
  refine (mid_mul hm).resolve_right fun h => ?_
  obtain ⟨p,hp,hneg,k,hk⟩ := mid_prime h
  have hpa := (hp.dvd_iff_one_le_factorization ha0).mpr (by omega)
  have hp1 : p ∣ n-1 := ha ▸ dvd_mul_of_dvd_right hpa D
  have he := hp.factorization_pos_of_dvd (by omega : n-1 ≠ 0) hp1
  have hpow : p^((n-1).factorization p) ∣ n-1 := Nat.ordProj_dvd _ _
  have hpD : p^((n-1).factorization p) ∣ D := by
    rcases mid_power_index hij hj hbad hp (mid_eleven hneg) he hpow with h1|h2
    · exact (Nat.dvd_gcd hpow h1.1).trans hl
    · exact (Nat.dvd_gcd hpow h2.1).trans hr'
  apply Nat.pow_succ_factorization_not_dvd (by omega : n-1 ≠ 0) hp
  rw [pow_succ]
  exact (Nat.mul_dvd_mul hpD hpa).trans (dvd_of_eq ha.symm)

theorem collision_middle_gcd {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ q : ℕ, q.Prime ∧ 8 ≤ q ∧ q ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : hasCollision (residues n 3)) :
    midNegative (Nat.gcd (n-1) (j*(n-j))) := by
  apply mid_divisor hij hj hbad hr (Nat.gcd_dvd_left _ _)
  · exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _)
  · exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) _)

theorem collision_middle_opposite {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ q : ℕ, q.Prime ∧ 8 ≤ q ∧ q ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : hasCollision (residues n 3)) :
    midNegative (Nat.gcd (n-1) j) ↔ ¬midNegative (Nat.gcd (n-1) (n-j)) := by
  let u := Nat.gcd (n-1) j
  let v := Nat.gcd (n-1) (n-j)
  have hu : u ∣ n-1 := Nat.gcd_dvd_left _ _
  have hv : v ∣ n-1 := Nat.gcd_dvd_left _ _
  have hc : Nat.Coprime u v := by
    have h₁ := (Nat.gcd_dvd_left u v).trans hu
    have h₂ := Nat.dvd_add ((Nat.gcd_dvd_left u v).trans (Nat.gcd_dvd_right _ _))
      ((Nat.gcd_dvd_right u v).trans (Nat.gcd_dvd_right _ _))
    rw [Nat.add_sub_of_le (show j ≤ n by omega)] at h₂
    have h₃ := Nat.dvd_sub h₂ h₁
    rw [show n-(n-1) = 1 by omega] at h₃
    exact Nat.eq_one_of_dvd_one h₃
  have hm := mid_divisor hij hj hbad hr (hc.mul_dvd_of_dvd_of_dvd hu hv)
    (dvd_mul_right u v) (dvd_mul_left v u)
  change midNegative u ↔ ¬midNegative v
  refine ⟨fun h1 h2 => ?_, fun h => (mid_mul hm).resolve_right h⟩
  rw [mid_iff,mid_sign_mul] at hm
  exact hm.not_ge (mul_nonneg_of_nonpos_of_nonpos ((mid_iff u).mp h1).le ((mid_iff v).mp h2).le)

theorem collision_middle_gcd_square {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hr : hasCollision (residues n 3)) (hs : IsSquare (Nat.gcd (n-1) (j*(n-j)))) :
    ∃ q : ℕ, q.Prime ∧ 8 ≤ q ∧ q ∣ Nat.gcd (n.choose 8) (n.choose j) := by
  by_contra hbad
  have h := collision_middle_gcd hij hj hbad hr
  obtain ⟨x,hx⟩ := hs
  rw [hx,← sq] at h
  exact mid_not_square x h

end Erdos699.Peaks.Eight
