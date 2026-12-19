module

public import Erdos699.EdgeUpper
public import Erdos699.EdgeLow
public import Erdos699.EdgeCRT

/-!
# Power restrictions in the remaining non-cubic columns

Every statement is a necessary condition on a counterexample.
The small fixed prime support at these indices is essential.
-/

@[expose] public section
namespace Erdos699.Edge
open Peaks

set_option exponentiation.threshold 1000000

private theorem middleSmall {n i : ℕ} (hi : i = 4 ∨ i = 5)
    (hn : 2^1024 ≤ n) (hu : n < 2^32768) : total n i^1200 ≤ n^2000 := by
  have ht := EdgeCRT.middle (i:=i) (j:=4) (d:=1) (c:=0) (ps:=[2,3])
    (by omega) (by decide +kernel) (le_trans (by decide +kernel : 34 ≤ 2^1024) hn) hn hu
  have he : 3*(indices i).card - 1 = 5 := by rcases hi with rfl | rfl <;> decide +kernel
  rw [he, pow_zero, one_mul] at ht
  rw [show 1200 = 3*400 by decide, show 2000 = 5*400 by decide, pow_mul, pow_mul]
  exact Nat.pow_le_pow_left ht _

private theorem middleOther {n i : ℕ} (hi : i = 6 ∨ i = 7)
    (hn : 2^1024 ≤ n) (hu : n < 2^32768) : total n i^1200 ≤ n^2800 := by
  have ht := EdgeCRT.middle (i:=i) (j:=6) (d:=2) (c:=0) (ps:=[2,3,5])
    (by omega) (by decide +kernel) (le_trans (by decide +kernel : 34 ≤ 2^1024) hn) hn hu
  have he : 3*(indices i).card - 2 = 7 := by rcases hi with rfl | rfl <;> decide +kernel
  rw [he, pow_zero, one_mul] at ht
  rw [show 1200 = 3*400 by decide, show 2800 = 7*400 by decide, pow_mul, pow_mul]
  exact Nat.pow_le_pow_left ht _

theorem four {n j : ℕ} (hij : 4 < j) (hj : j ≤ n/2) (hn : 2^1024 ≤ n)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 4 ≤ p ∧ p ∣ Nat.gcd (n.choose 4) (n.choose j)) :
    n^14 < j^25 := by
  let g := Nat.gcd (n.choose 4) (n.choose j)
  have hg : g^1200 ≤ n^2110 := by
    apply (Nat.pow_le_pow_left (gcd_le_total hij hj (by decide) hbad) _).trans
    rcases lt_or_ge n (2^32768) with hu | hu
    · exact (middleSmall (.inl rfl) hn hu).trans
        (Nat.pow_le_pow_right (by omega) (by decide))
    exact EdgeLow.tail4 (.inl rfl) hu
  have hB := Nat.choose_pos hij.le
  have hgp : 0 < g := Nat.gcd_pos_of_pos_left _ (Nat.choose_pos (by omega : 4 ≤ n))
  have hv : n.choose 4 ≤ g * j.choose 4 :=
    Nat.le_of_dvd (Nat.mul_pos hgp hB) (choose_dvd_gcd_mul hij.le)
  have hx : n^4 ≤ j^4 * g := by
    apply Nat.le_of_mul_le_mul_left _ hB
    apply (choose_mul_pow_le (i := 4) (show j ≤ n by omega)).trans
    exact (Nat.mul_le_mul_right _ hv).trans_eq (by ac_rfl)
  have h : n^(4*1200) ≤ j^(4*1200)*n^2110 := by
    rw [pow_mul, pow_mul]
    apply (Nat.pow_le_pow_left hx _).trans
    rw [mul_pow]
    exact Nat.mul_le_mul_left _ hg
  exact compare (by omega) h (by decide)

theorem five {n j : ℕ} (hij : 5 < j) (hj : j ≤ n/2) (hn : 2^1024 ≤ n)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ p ∣ Nat.gcd (n.choose 5) (n.choose j)) :
    n^37 < j^50 := by
  have hg := Nat.pow_le_pow_left (gcd_le_total hij hj (by decide) hbad) 1200
  rcases lt_or_ge n (2^32768) with hu | hu
  · exact force (u:=4) (v:=3) (W:=70) (C:=83) hij hj hn
      (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (hg.trans (middleSmall (.inr rfl) hn hu)) (by decide +kernel)
  exact force (u:=4) (v:=3) (W:=70) (C:=3) hij hj hu
      (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (hg.trans (EdgeLow.tail4 (.inr rfl) hu)) (by decide +kernel)

theorem six {n j : ℕ} (hij : 6 < j) (hj : j ≤ n/2) (hn : 2^1024 ≤ n)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 6 ≤ p ∧ p ∣ Nat.gcd (n.choose 6) (n.choose j)) :
    n^5 < j^8 := by
  have hg := Nat.pow_le_pow_left (gcd_le_total hij hj (by decide) hbad) 1200
  rcases lt_or_ge n (2^32768) with hu | hu
  · exact force (u:=5) (v:=3) (W:=94) (C:=111) hij hj hn
      (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (hg.trans (middleOther (.inl rfl) hn hu)) (by decide +kernel)
  exact force (u:=5) (v:=3) (W:=94) (C:=4) hij hj hu
      (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (hg.trans (EdgeLow.tail6 (.inl rfl) hu)) (by decide +kernel)

theorem seven {n j : ℕ} (hij : 7 < j) (hj : j ≤ n/2) (hn : 2^1024 ≤ n)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 7 ≤ p ∧ p ∣ Nat.gcd (n.choose 7) (n.choose j)) :
    n^4 < j^5 := by
  have hg := Nat.pow_le_pow_left (gcd_le_total hij hj (by decide) hbad) 1200
  rcases lt_or_ge n (2^32768) with hu | hu
  · exact force (u:=5) (v:=4) (W:=138) (C:=162) hij hj hn
      (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (hg.trans (middleOther (.inr rfl) hn hu)) (by decide +kernel)
  exact force (u:=5) (v:=4) (W:=138) (C:=6) hij hj hu
      (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (hg.trans (EdgeLow.tail6 (.inr rfl) hu)) (by decide +kernel)

theorem eight {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2) (hn : 2^1024 ≤ n)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j)) :
    n^2 < j^3 := by
  rcases lt_or_ge n (2^524288) with hu | hu
  · exact force (u:=7) (v:=4) (W:=193) (C:=453) hij hj hn
      (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (middleTen hij hj (.inl rfl) hbad hn hu) (by decide +kernel)
  exact force (u:=7) (v:=4) (W:=193) (C:=1) hij hj hu
      (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (upperTen hij hj (.inl rfl) hbad hu) (by decide +kernel)

theorem nine {n j : ℕ} (hij : 9 < j) (hj : j ≤ n/2) (hn : 2^1024 ≤ n)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 9 ≤ p ∧ p ∣ Nat.gcd (n.choose 9) (n.choose j)) :
    n^4 < j^5 := by
  rcases lt_or_ge n (2^524288) with hu | hu
  · exact force (u:=7) (v:=5) (W:=257) (C:=603) hij hj hn
      (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (middleTen hij hj (.inr rfl) hbad hn hu) (by decide +kernel)
  exact force (u:=7) (v:=5) (W:=257) (C:=2) hij hj hu
      (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (upperTen hij hj (.inr rfl) hbad hu) (by decide +kernel)

theorem fourteen {n j : ℕ} (hij : 14 < j) (hj : j ≤ n/2) (hn : 2^1024 ≤ n)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 14 ≤ p ∧ p ∣ Nat.gcd (n.choose 14) (n.choose j)) :
    n^8 < j^9 := by
  rcases lt_or_ge n (2^147456) with hu | hu
  · exact force (u:=10) (v:=9) (W:=800) (C:=938) hij hj hn
      (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (middleFourteen hij hj hbad hn hu) (by decide +kernel)
  exact force (u:=10) (v:=9) (W:=800) (C:=7) hij hj hu
      (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (upperFourteen hij hj hbad hu) (by decide +kernel)

end Erdos699.Edge

namespace Erdos699

/-- For each non-cubic unresolved column, counterexamples must stay away from
the left end of sufficiently large rows. -/
theorem edge_powers {n i j : ℕ} (hij : i < j) (hj : j ≤ n/2) (hn : 2^1024 ≤ n)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j)) :
    (i = 4 → n^14 < j^25) ∧ (i = 5 → n^37 < j^50) ∧
    (i = 6 → n^5 < j^8) ∧ (i = 7 → n^4 < j^5) ∧
    (i = 8 → n^2 < j^3) ∧ (i = 9 → n^4 < j^5) ∧
    (i = 14 → n^8 < j^9) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro rfl; exact Edge.four hij hj hn hbad
  · rintro rfl; exact Edge.five hij hj hn hbad
  · rintro rfl; exact Edge.six hij hj hn hbad
  · rintro rfl; exact Edge.seven hij hj hn hbad
  · rintro rfl; exact Edge.eight hij hj hn hbad
  · rintro rfl; exact Edge.nine hij hj hn hbad
  · rintro rfl; exact Edge.fourteen hij hj hn hbad

end Erdos699
