module

public import Erdos699.CubicLabelLarge

/-!
# Coupling the middle group to the adjacent residues of j modulo n

For D dividing both the row and j²−1, D is coprime to the odd
middle group B and to n−1. All three factors can be retained in
one size comparison. No prime-power hypothesis is needed on D or B.
-/

@[expose] public section
namespace Erdos699I3

theorem i3_middle_divisor {n j B D : ℕ} (hj : 3 < j) (hjn : 2*j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2)
    (hM : B ∣ (n-2)/2) (hJ : B ∣ j-1) (hd : D ∣ n) (hdj : D ∣ j^2-1) :
    4*D*B^2 < 3*n ∧ (¬3 ∣ n-1 → 4*D*B^2 < n) := by
  let c := n-j
  have hc : j+c=n := by unfold c; omega
  have hc0 : 3<c := by omega
  obtain ⟨h4,_,h1,_⟩ := i3_constraints hj hjn hg
  have hq : B ∣ n-2 := hM.trans (Nat.div_dvd_of_dvd (by omega : 2 ∣ n-2))
  have hbo := Odd.of_dvd_nat (Nat.odd_iff.mpr (by omega : (n-2)/2%2=1)) hM
  have hbn : B.Coprime n := by
    have hh : B.Coprime 2 := Nat.coprime_two_right.mpr hbo
    obtain ⟨a,ha⟩ := hq
    rw [show n=2+B*a by omega,mul_comm B a]
    exact (Nat.coprime_add_mul_right_right _ _ _).mpr hh
  have hbc : B.Coprime (n-1) := by
    apply Nat.Coprime.of_dvd_left hq
    rw [show n-1=n-2+1 by omega,Nat.coprime_self_add_right]
    exact Nat.coprime_one_right _
  have hdc : D.Coprime (n-1) :=
    Nat.Coprime.of_dvd_left hd ((Nat.coprime_self_sub_right (by omega : 1 ≤ n)).mpr
      (Nat.coprime_one_right _))
  have hdv : D ∣ (j-1)*(c-1) := by
    apply (Nat.dvd_add_right hdj).mp
    rw [show j^2-1+(j-1)*(c-1)=n*(j-1) by
      zify [show 1 ≤ j by omega,show 1 ≤ c by omega,show 1 ≤ j^2 by nlinarith]
      rw [← hc]; push_cast; ring]
    exact hd.mul_right _
  have hbv : B^2 ∣ (j-1)*(c-1) := by
    rw [sq]
    apply Nat.mul_dvd_mul hJ
    rw [show c-1=n-2-(j-1) by omega]
    exact Nat.dvd_sub hq hJ
  have hdbv := (((hbn.of_dvd_right hd).symm).pow_right 2).mul_dvd_of_dvd_of_dvd hdv hbv
  have hco := hdc.mul_left (hbc.pow_left 2)
  have hh : n-1 ∣ 3*((j-1)*(c-1)) := by
    apply (Nat.dvd_add_left h1).mp
    rw [show 3*((j-1)*(c-1))+3*(j*(j-1))=(n-1)*(3*(j-1)) by
      zify [show 1 ≤ n by omega,show 1 ≤ j by omega,show 1 ≤ c by omega]
      rw [← hc]; push_cast; ring]
    exact dvd_mul_right _ _
  have hs : 4*((j-1)*(c-1)) < n*(n-1) := by
    zify [show 1 ≤ n by omega,show 1 ≤ j by omega,show 1 ≤ c by omega]
    rw [← hc]; push_cast
    linarith only [sq_nonneg ((j:ℤ)-c),show 4 ≤ (j:ℤ) by omega,show 4 ≤ (c:ℤ) by omega]
  have hv : 0 < (j-1)*(c-1) := Nat.mul_pos (by omega) (by omega)
  constructor
  · have hm := hco.mul_dvd_of_dvd_of_dvd (hdbv.mul_left 3) hh
    have hle := Nat.le_of_dvd (Nat.mul_pos (by decide : 0 < 3) hv) hm
    apply Nat.lt_of_mul_lt_mul_right (a := n-1)
    linarith only [hle,hs]
  · intro h3
    have hdiv := (Nat.prime_three.coprime_iff_not_dvd.mpr h3).symm.dvd_of_dvd_mul_left hh
    have hle := Nat.le_of_dvd hv (hco.mul_dvd_of_dvd_of_dvd hdbv hdiv)
    apply Nat.lt_of_mul_lt_mul_right (a := n-1)
    linarith only [hle,hs]

theorem i3_middle_gcd {n j : ℕ} (hj : 3 < j) (hjn : 2*j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2) :
    let B := ((n-2)/2).gcd (j-1)
    let D := n.gcd (j^2-1)
    4*D*B^2 < 3*n ∧ (¬3 ∣ n-1 → 4*D*B^2 < n) :=
  i3_middle_divisor hj hjn hg (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
    (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)

theorem i3_middle_odd {n j : ℕ} (hj : 3 < j) (hjn : 2*j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2)
    (ho : Odd j) :
    let B := ((n-2)/2).gcd (j-1)
    32*B^2 < 3*n ∧ (3 ∣ n → ¬3 ∣ j → 96*B^2 < n) := by
  have h8 := (pow_dvd_pow 2 (by decide : 3 ≤ 54)).trans (i3_frontier hj hjn hg).1
  change 8 ∣ n at h8
  have h8j : 8 ∣ j^2-1 := by have := Cover.odd_square ho; omega
  refine ⟨(i3_middle_divisor hj hjn hg (Nat.gcd_dvd_left _ _)
    (Nat.gcd_dvd_right _ _) h8 h8j).1,?_⟩
  intro hn hj3
  have h3 : 3 ∣ j^2-1 := by
    have h : j^2%3=1 := by
      rw [sq,Nat.mul_mod]
      rcases (show j%3=1 ∨ j%3=2 by omega) with h|h <;> rw [h]
    omega
  exact (i3_middle_divisor hj hjn hg (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
    (by omega : 24 ∣ n) (by omega : 24 ∣ j^2-1)).2 (by omega)

end Erdos699I3
