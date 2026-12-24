module

public import Erdos699.SevenAPConstants
public import Erdos699.SevenFactors

/-!
# The middle factor of the three consecutive positions

In a candidate row, every small prime has level at least 1097.
Three of the joint alternatives have a branch below that floor.
-/

@[expose] public section
namespace Erdos699.Seven
open Peaks Peaks.Slots

set_option exponentiation.threshold 1000000

private theorem floor_level {n j p : ℕ} (hn : 2^524288 ≤ n) (hp : p.Prime)
    (hl : n^12057 < (p^(Nat.gcd (n.choose 7) (n.choose j)).factorization p)^26400) :
    1097 ≤ Ten.level n 7 p := by
  have hn1 : 1 < n := by omega
  have hu : (top n 7 p)^2400 ≤ n^Ten.level n 7 p := Nat.le_pow_clog hn1 _
  by_contra! h
  have ha := Nat.pow_le_pow_left hu 11
  rw [← pow_mul, ← pow_mul] at ha
  have hm := hl.trans_le (Nat.pow_le_pow_left (part_le (j:=j) (by omega : 7 < n) hp) 26400)
  exact (not_le_of_gt hm) (ha.trans (Nat.pow_le_pow_right (by omega) (by omega)))

private theorem ends {a b n P Q : ℕ} (h : (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0))
    (hp : P ∣ n-a) (hq : Q ∣ n-b) : P*Q ∣ n*(n-2) := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact mul_dvd_mul hp hq
  · rw [mul_comm P]
    exact mul_dvd_mul hq hp

def Joint (n : ℕ) : Prop :=
  let a := Ten.level n 7 2
  let b := Ten.level n 7 3
  let c := Ten.level n 7 5
  1097 ≤ a ∧ 1097 ≤ b ∧ 1097 ≤ c ∧
  (n%8 = 1 → a ≤ 1629 ∨ b ≤ 1290 ∨ c ≤ 1891) ∧
  (n%9 = 1 → (a ≤ 1741 ∨ b ≤ 1583 ∨ c ≤ 1159) ∧
    (a ≤ 1743 ∨ b ≤ 1574 ∨ c ≤ 1153) ∧ (a ≤ 1804 ∨ b ≤ 1430)) ∧
  (n%25 = 1 → (a ≤ 1996 ∨ c ≤ 1545) ∧ (a ≤ 1715 ∨ c ≤ 1972))

theorem joint {n j : ℕ} (hn : 2^524288 ≤ n) (hij : 7 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 7 ≤ p ∧ p ∣ Nat.gcd (n.choose 7) (n.choose j))
    (hshape : ({n%8,n%9,n%25} : Finset ℕ) = {0,1,2})
    (h2 : top n 7 2 ∣ n-n%8) (h3 : top n 7 3 ∣ n-n%9) (h5 : top n 7 5 ∣ n-n%25) :
    Joint n := by
  have hz : 0 ∈ ({n%8,n%9,n%25} : Finset ℕ) := hshape.symm ▸ (by decide : 0 ∈ ({0,1,2} : Finset ℕ))
  have ht : 2 ∈ ({n%8,n%9,n%25} : Finset ℕ) := hshape.symm ▸ (by decide : 2 ∈ ({0,1,2} : Finset ℕ))
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz ht
  obtain ⟨u,v,w⟩ := strong_factors hn hij hj hbad
  have ha := floor_level hn Nat.prime_two u
  have hb := floor_level hn Nat.prime_three v
  have hc := floor_level hn (by decide : Nat.Prime 5) w
  refine ⟨ha,hb,hc,?_,?_,?_⟩
  · intro he
    rw [he] at h2
    exact AP.atTwo.bound hn h2 (ends (by omega) h3 h5) AP.atTwo_ok
  · intro he
    rw [he] at h3
    have hs := ends (by omega) h2 h5
    have h₁ := AP.atThree.bound hn h3 hs AP.atThree_ok
    have h₂ := AP.atThreeB.bound hn h3 hs AP.atThreeB_ok
    have h₃ := AP.atThreeC.bound hn h3 hs AP.atThreeC_ok
    change Ten.level n 7 3 ≤ 1583 ∨ Ten.level n 7 2 ≤ 1741 ∨ Ten.level n 7 5 ≤ 1159 at h₁
    change Ten.level n 7 3 ≤ 1574 ∨ Ten.level n 7 2 ≤ 1743 ∨ Ten.level n 7 5 ≤ 1153 at h₂
    change Ten.level n 7 3 ≤ 1430 ∨ Ten.level n 7 2 ≤ 1804 ∨ Ten.level n 7 5 ≤ 1048 at h₃
    omega
  · intro he
    rw [he] at h5
    have hs := ends (by omega) h2 h3
    have h₁ := AP.atFive.bound hn h5 hs AP.atFive_ok
    have h₂ := AP.atFiveB.bound hn h5 hs AP.atFiveB_ok
    change Ten.level n 7 5 ≤ 1545 ∨ Ten.level n 7 2 ≤ 1996 ∨ Ten.level n 7 3 ≤ 1055 at h₁
    change Ten.level n 7 5 ≤ 1972 ∨ Ten.level n 7 2 ≤ 1715 ∨ Ten.level n 7 3 ≤ 907 at h₂
    omega

end Erdos699.Seven
