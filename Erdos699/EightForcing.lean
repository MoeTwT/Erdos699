module

public import Erdos699.EightLoss
public import Erdos699.EightEarly

/-!
# Four necessary prime powers and four blocks of carries

The left side of the prime-power bound is evaluated on the gcd itself.
For the residue bounds we instead remove a whole clean part of one peak
before comparing the three remaining prime powers.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight
open Slots Finset

set_option exponentiation.threshold 100000000
set_option maxHeartbeats 1600000

theorem large {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j)) :
    2^100000000 ≤ n :=
  le_of_not_gt (fun h => hbad (eight_initial hij hj h))

theorem part_le {n j p : ℕ} (hn : 8 < n) (hp : p.Prime) :
    p^(Nat.gcd (n.choose 8) (n.choose j)).factorization p ≤ top n 8 p := by
  have hc := Nat.choose_pos hn.le
  have hg := Nat.gcd_pos_of_pos_left (n.choose j) hc
  exact Nat.pow_le_pow_right hp.pos ((Nat.factorization_le_factorization_of_dvd_right
    (Nat.gcd_dvd_left _ _) hg.ne' hc.ne').trans (short_valuation hn hp))

private theorem split {g : ℕ} (hg : 0 < g)
    (hs : ∀ p : ℕ, p.Prime → p ∣ g → p < 8) :
    g = ∏ p ∈ indices 8, p ^ g.factorization p := by
  have hsub : g.primeFactors ⊆ indices 8 := fun p hp =>
    mem_filter.mpr ⟨mem_range.mpr (hs p (Nat.prime_of_mem_primeFactors hp)
      (Nat.dvd_of_mem_primeFactors hp)),Nat.prime_of_mem_primeFactors hp⟩
  refine (Nat.prod_primeFactors_pow_factorization hg.ne').trans (prod_subset hsub ?_)
  intro p hp h
  have nd : ¬ p ∣ g := fun hd => h (Nat.mem_primeFactors.mpr ⟨(mem_filter.mp hp).2,hd,hg.ne'⟩)
  rw [Nat.factorization_eq_zero_of_not_dvd nd, pow_zero]

theorem force_part {n j b : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hp : b ∈ indices 8) :
    n^threshold b < (b^(Nat.gcd (n.choose 8) (n.choose j)).factorization b)^1000000 := by
  let g := Nat.gcd (n.choose 8) (n.choose j)
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (Nat.choose_pos (by omega : 8 ≤ n))
  have he := split hg (fun p h h' => lt_of_not_ge (fun h8 => hbad ⟨p,h,h8,h'⟩))
  have hs : g ≤ b^g.factorization b * others n b := calc
    _ = (∏ p ∈ indices 8, p^g.factorization p) := he
    _ = b^g.factorization b * ∏ p ∈ (indices 8).erase b, p^g.factorization p :=
      (mul_prod_erase _ (fun p => p ^ g.factorization p) hp).symm
    _ ≤ _ := by
      rw [others, show (indices 8).filter (· ≠ b) = (indices 8).erase b by ext x; simp [and_comm]]
      apply Nat.mul_le_mul_left
      apply prod_le_prod
      intro p h
      exact part_le (n:=n) (j:=j) (by omega) (mem_filter.mp (mem_of_mem_erase h)).2
  apply scaling (large hij hj hbad) (by omega) hp
  exact (P80.bound hij hj).trans
    (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by decide : 1905 ≤ 4800))
      (Nat.pow_le_pow_left hs _))

private theorem reflect {n j q t : ℕ} (hj : j ≤ n) (ht : t ≤ n)
    (hd : q ∣ n-t) (h : (n-j) % q ≤ t) : j % q ≤ t := by
  let x := (n-j)%q
  have hcon : x ≡ n-j [MOD q] := Nat.mod_modEq (n-j) _
  have he : t-x ≡ j [MOD q] := by
    apply Nat.ModEq.add_left_cancel hcon
    rw [Nat.add_sub_of_le (show x ≤ t from h), Nat.sub_add_cancel hj]
    exact (Nat.modEq_iff_dvd' ht).mpr hd
  exact (show j % q = (t-x)%q from he.symm).trans_le ((Nat.mod_le _ _).trans (Nat.sub_le _ _))

theorem carry_block {n j b a : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hp : b ∈ indices 8) (ha : a ≤ depth n 8 b)
    (hs : (b^(depth n 8 b-a))^1000000 ≤ n^threshold b) :
    n % top n 8 b < j % b^a ∧ n % top n 8 b < (n-j) % b^a := by
  choose pos ht hd using fun p => locate (by decide : 1 ≤ 8) n p
  have htn : pos b ≤ n := by have := ht b; omega
  have hlt : pos b < j % b^a := by
    by_contra! h
    exact hs.not_gt (loss (large hij hj hbad) hij hj ht hd hbad hp ha h)
  have hv : pos b < (n-j) % b^a := by
    by_contra! h
    exact hlt.not_ge (reflect (by omega) htn ((pow_dvd_pow b ha).trans (hd b)) h)
  have hpos := (mem_filter.mp hp).2.pos
  have htop : pos b < top n 8 b := hlt.trans_le
    ((Nat.mod_lt j (pow_pos hpos _)).le.trans (Nat.pow_le_pow_right hpos ha))
  have hr : n % top n 8 b = pos b % top n 8 b :=
    ((Nat.modEq_iff_dvd' htn).mpr (hd b)).symm
  rw [hr,Nat.mod_eq_of_lt htop]
  exact ⟨hlt,hv⟩

theorem carries {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (b : ℕ) (hp : b ∈ indices 8) :
    n % top n 8 b < j % top n 8 b ∧ n % top n 8 b < (n-j) % top n 8 b := by
  apply carry_block hij hj hbad hp (le_refl _)
  rw [Nat.sub_self, pow_zero, one_pow]
  exact pow_pos (by omega : 0 < n) _

end Erdos699.Peaks.Eight
