module

public import Erdos699.SevenResidues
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
  2^524288 ≤ n ∧ (4 ∣ n ∨ 9 ∣ n ∨ 25 ∣ n) ∧ n % 1800 ∈ classes ∧
  tag n ∈ tags ∧ AtSlots n (n%8) (n%9) (n%25) ∧ Joint n ∧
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
  exact ⟨hn,Row.seven hij hj hb,residue h,ht,hd,
    joint hn hij hj hb (tag_shape ht) hd.1 hd.2.1 hd.2.2,
    fun _ => lift_tag h,growth (le_trans (by decide +kernel) hn) hij hj,strong_factors hn hij hj hb⟩

theorem outside {n j : ℕ} (hij : 7 < j) (hj : j ≤ n/2) (h : n % 1800 ∉ classes) :
    ∃ p : ℕ, p.Prime ∧ 7 ≤ p ∧ p ∣ Nat.gcd (n.choose 7) (n.choose j) := by
  by_contra hb
  exact h (residue ⟨j,hij,hj,hb⟩)

/-- The ordered offsets (0,1,2) correspond to this entire residue class. -/
theorem residue352 {n j : ℕ} (hij : 7 < j) (hj : j ≤ n/2) (h : n % 1800 = 352) :
    ∃ p : ℕ, p.Prime ∧ 7 ≤ p ∧ p ∣ Nat.gcd (n.choose 7) (n.choose j) :=
  outside hij hj (by rw [h]; decide +kernel)

theorem outside_high {n j : ℕ} (hij : 7 < j) (hj : j ≤ n/2)
    (h : (n % 2^100000,n % 3^100000,n % 5^100000) ∉ tags) :
    ∃ p : ℕ, p.Prime ∧ 7 ≤ p ∧ p ∣ Nat.gcd (n.choose 7) (n.choose j) := by
  by_contra hb
  exact h (high_tag ⟨j,hij,hj,hb⟩)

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
