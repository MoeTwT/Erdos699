module

public import Erdos699.Eighth
public import Erdos699.SevenClosure
public import Erdos699.NineClosure

/-!
# Residues of an exceptional eighth-column pair

The theorem at seven constrains every row. The ninth column supplies
a further factor at n-8 when the other column is larger than nine.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight

theorem row_mod49 {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j)) :
    n % 49 < 7 ∧ 7 ∣ Nat.gcd (n.choose 8) (n.choose j) := by
  obtain ⟨p,hp,h7,hd⟩ := Erdos699.Seven.column_seven (by omega : 7 < j) hj
  obtain ⟨ha,hb⟩ := Nat.dvd_gcd_iff.mp hd
  have hmul : p ∣ n.choose 8 * 8 := by
    rw [show n.choose 8 * 8 = n.choose 7 * (n-7) from Nat.choose_succ_right_eq n 7]
    exact dvd_mul_of_dvd_left ha _
  have he : p ∣ n.choose 8 := (hp.dvd_mul.mp hmul).resolve_right (by
    intro h
    have := hp.dvd_of_dvd_pow (show p ∣ 2^3 from h)
    have := Nat.le_of_dvd (by decide : 0 < 2) this
    omega)
  have hg := Nat.dvd_gcd he hb
  have hpeq : p = 7 := by
    by_contra h
    exact hbad ⟨p,hp,by omega,hg⟩
  subst p
  have hres := (multiplied_position (by decide : 0 < 7) (by omega : 7 ≤ n)
    hp (by decide : (7 : ℕ) ≠ 0) ha).1
  rw [show 7*7 = 7^2 by rfl, Nat.factorization_pow_self hp] at hres
  exact ⟨hres,hg⟩

/-- The adjacent ninth column supplies a prime at the previously missing
position 8. This conclusion does not require a lower bound on n. -/
theorem outer_factor {n j : ℕ} (hij : 9 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j)) :
    ∃ p : ℕ, p.Prime ∧ 9 ≤ p ∧ p ∣ n-8 ∧ p ∣ n.choose j := by
  obtain ⟨p,hp,h9,hd⟩ := Erdos699.column_nine hij hj
  obtain ⟨ha,hb⟩ := Nat.dvd_gcd_iff.mp hd
  have hmul : p ∣ n.choose 8 * (n-8) := by
    rw [← Nat.choose_succ_right_eq]
    exact dvd_mul_of_dvd_left ha _
  exact ⟨p,hp,h9,(hp.dvd_mul.mp hmul).resolve_left
    (fun h => hbad ⟨p,hp,by omega,Nat.dvd_gcd h hb⟩),hb⟩

end Erdos699.Peaks.Eight
