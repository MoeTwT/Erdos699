module

public import Erdos699.SevenResidues
public import Erdos699.SevenLargeCRT
public import Erdos699.SevenJoint
public import Erdos699.RowSixPowers

/-!
# What remains of the seventh column

The unrestricted column and the residual statement have the same truth
value. The restriction on the row does not place an upper bound on it.
-/

@[expose] public section
namespace Erdos699.Seven

set_option exponentiation.threshold 1000000

def Restrictions (n j : ℕ) : Prop :=
  2^332200004 ≤ n ∧ (4 ∣ n ∨ 9 ∣ n ∨ 25 ∣ n) ∧ n % 1800 ∈ classes ∧
  tag n ∈ survivors ∧ AtSlots n (n%8) (n%9) (n%25) ∧ Joint n ∧ Limits n ∧
  (∀ t : ℕ, t < 3 → ∃ p ∈ ({2,3,5} : Finset ℕ), ∃ e : ℕ, p^e ∣ n-t ∧ n < (p^e)^2) ∧
  (∀ k : ℕ, 3 ≤ k → (5^k)^11 ≤ n^5 → (n % 2^k, n % 3^k, n % 5^k) = tag n) ∧
  (let g := Nat.gcd (n.choose 7) (n.choose j)
   n^23 < 2^105 * g^11 ∧ n^12057 < (2^g.factorization 2)^26400 ∧
     n^12057 < (3^g.factorization 3)^26400 ∧ n^12057 < (5^g.factorization 5)^26400)

theorem restrictions {n j : ℕ} (hij : 7 < j) (hj : j ≤ n/2)
    (hb : ¬∃ p : ℕ, p.Prime ∧ 7 ≤ p ∧ p ∣ Nat.gcd (n.choose 7) (n.choose j)) :
    Restrictions n j := by
  have h : Bad n := ⟨j,hij,hj,hb⟩
  have hn := floor_of_bad h
  obtain ⟨ht,hd⟩ := pattern hij hj hb
  exact ⟨floor_large h,Row.seven hij hj hb,residue h,survivor h,hd,
    joint hn hij hj hb (tag_shape ht) hd.1 hd.2.1 hd.2.2,
    limits h, dominant h, fun _ => lift_tag h,growth (le_trans (by decide +kernel) hn) hij hj,strong_factors hn hij hj hb⟩

/-- A single factor without a sufficiently large power suffices. -/
theorem of_small_factor {n j t : ℕ} (hij : 7 < j) (hj : j ≤ n/2) (ht : t < 3)
    (hs : ∀ p ∈ ({2,3,5} : Finset ℕ), ∀ e : ℕ, p^e ∣ n-t → (p^e)^2 ≤ n) :
    ∃ p : ℕ, p.Prime ∧ 7 ≤ p ∧ p ∣ Nat.gcd (n.choose 7) (n.choose j) := by
  by_contra hb
  obtain ⟨p,hp,e,hd,hg⟩ := dominant ⟨j,hij,hj,hb⟩ t ht
  exact (not_le_of_gt hg) (hs p hp e hd)

theorem outside {n j : ℕ} (hij : 7 < j) (hj : j ≤ n/2) (h : n % 1800 ∉ classes) :
    ∃ p : ℕ, p.Prime ∧ 7 ≤ p ∧ p ∣ Nat.gcd (n.choose 7) (n.choose j) := by
  by_contra hb
  exact h (residue ⟨j,hij,hj,hb⟩)

/-- The ordered offsets (0,1,2) correspond to this entire residue class. -/
theorem residue352 {n j : ℕ} (hij : 7 < j) (hj : j ≤ n/2) (h : n % 1800 = 352) :
    ∃ p : ℕ, p.Prime ∧ 7 ≤ p ∧ p ∣ Nat.gcd (n.choose 7) (n.choose j) :=
  outside hij hj (by rw [h]; decide +kernel)

/-- The ordered offsets (2,1,0) correspond to this entire residue class. -/
theorem residue1450 {n j : ℕ} (hij : 7 < j) (hj : j ≤ n/2) (h : n % 1800 = 1450) :
    ∃ p : ℕ, p.Prime ∧ 7 ≤ p ∧ p ∣ Nat.gcd (n.choose 7) (n.choose j) :=
  outside hij hj (by rw [h]; decide +kernel)

/-- This residue would put the three peaks at (2,0,1). -/
theorem residue1026 {n j : ℕ} (hij : 7 < j) (hj : j ≤ n/2) (h : n % 1800 = 1026) :
    ∃ p : ℕ, p.Prime ∧ 7 ≤ p ∧ p ∣ Nat.gcd (n.choose 7) (n.choose j) :=
  outside hij hj (by rw [h]; decide +kernel)

/-- This residue would put the three peaks at (1,2,0). -/
theorem residue425 {n j : ℕ} (hij : 7 < j) (hj : j ≤ n/2) (h : n % 1800 = 425) :
    ∃ p : ℕ, p.Prime ∧ 7 ≤ p ∧ p ∣ Nat.gcd (n.choose 7) (n.choose j) :=
  outside hij hj (by rw [h]; decide +kernel)

/-- The peak at five can only occur at the middle or the last position. -/
theorem outside_mod_twenty_five {n j : ℕ} (hij : 7 < j) (hj : j ≤ n/2)
    (h : n % 25 ≠ 1) (h' : n % 25 ≠ 2) :
    ∃ p : ℕ, p.Prime ∧ 7 ≤ p ∧ p ∣ Nat.gcd (n.choose 7) (n.choose j) := by
  apply outside hij hj
  intro he
  simp only [classes, Finset.mem_insert, Finset.mem_singleton] at he
  omega

/-- Every failing row has remainder zero or one modulo eight. -/
theorem outside_mod_eight {n j : ℕ} (hij : 7 < j) (hj : j ≤ n/2) (h : 2 ≤ n % 8) :
    ∃ p : ℕ, p.Prime ∧ 7 ≤ p ∧ p ∣ Nat.gcd (n.choose 7) (n.choose j) := by
  by_contra hb
  have ht : ∀ t ∈ survivors, t.1 < 2 := by decide +kernel
  exact (not_lt_of_ge h) (ht _ (survivor ⟨j,hij,hj,hb⟩))

/-- In a failing row the peak at 3 must occur at one of the two endpoints. -/
theorem outside_mod_nine {n j : ℕ} (hij : 7 < j) (hj : j ≤ n/2)
    (h : n % 9 ≠ 0) (h' : n % 9 ≠ 2) :
    ∃ p : ℕ, p.Prime ∧ 7 ≤ p ∧ p ∣ Nat.gcd (n.choose 7) (n.choose j) := by
  apply outside hij hj
  intro he
  simp only [classes, Finset.mem_insert, Finset.mem_singleton] at he
  omega

theorem one_mod_three {n j : ℕ} (hij : 7 < j) (hj : j ≤ n/2) (h : n % 3 = 1) :
    ∃ p : ℕ, p.Prime ∧ 7 ≤ p ∧ p ∣ Nat.gcd (n.choose 7) (n.choose j) :=
  outside_mod_nine hij hj (by omega) (by omega)

theorem outside_high {n j : ℕ} (hij : 7 < j) (hj : j ≤ n/2)
    (h : (n % 2^100000,n % 3^100000,n % 5^100000) ∉ survivors) :
    ∃ p : ℕ, p.Prime ∧ 7 ≤ p ∧ p ∣ Nat.gcd (n.choose 7) (n.choose j) := by
  by_contra hb
  exact h (high_tag ⟨j,hij,hj,hb⟩)

/-- Only 2 or 5 can supply the large prime power at the middle position. -/
theorem middle_power {n : ℕ} (h : Bad n) : 2^100000 ∣ n-1 ∨ 5^100000 ∣ n-1 := by
  have hm : ∀ t ∈ survivors, t.1 = 1 ∨ t.2.2 = 1 := by decide +kernel
  have hpos : n % 2^100000 = 1 ∨ n % 5^100000 = 1 := hm _ (high_tag h)
  rcases hpos with he | he
  · left
    rw [← he]
    exact Nat.dvd_sub_mod n
  · right
    rw [← he]
    exact Nat.dvd_sub_mod n

theorem column_iff :
    (∀ n j : ℕ, 7 < j → j ≤ n/2 →
      ∃ p : ℕ, p.Prime ∧ 7 ≤ p ∧ p ∣ Nat.gcd (n.choose 7) (n.choose j)) ↔
    (∀ n j : ℕ, 7 < j → j ≤ n/2 → Restrictions n j →
      ∃ p : ℕ, p.Prime ∧ 7 ≤ p ∧ p ∣ Nat.gcd (n.choose 7) (n.choose j)) := by
  refine ⟨fun h n j hi hj _ => h n j hi hj, ?_⟩
  intro h n j hi hj
  by_contra hb
  exact hb (h n j hi hj (restrictions hi hj hb))

end Erdos699.Seven
