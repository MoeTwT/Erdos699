module

public import Erdos699.EightForcing
public import Erdos699.CarryPosition
public import Erdos699.SevenConics

/-!
# How the seventh column constrains the eighth

In an exceptional pair, the seventh gcd has no prime factor above seven.
A prime attaining its maximum at the last position does not occur in
this gcd. Even if several primes attain their maxima at the same position,
their contribution divides just the one integer at that position.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight
open Finset Slots

set_option exponentiation.threshold 1000000000

private theorem scale_peak (x k : ℕ) :
    (x^(100*k))^1000000 = (x^100000000)^k := by
  rw [← pow_mul, ← pow_mul, mul_comm 100 k, mul_assoc, mul_comm k]
  rfl

theorem top_lower {n j p : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hp : p ∈ indices 8) :
    2^(100*threshold p) < top n 8 p := by
  have hpr := (mem_filter.mp hp).2
  apply (Nat.pow_lt_pow_iff_left (by decide : (1000000 : ℕ) ≠ 0)).mp
  rw [scale_peak]
  exact (Nat.pow_le_pow_left (large hij hj hbad) _).trans_lt
    ((force_part hij hj hbad hp).trans_le
      (Nat.pow_le_pow_left (part_le (j:=j) (by omega : 8 < n) hpr) _))

private theorem top_eight {n j p : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hp : p ∈ indices 8) : 8 ≤ top n 8 p := by
  have hh : 3 ≤ 100*threshold p := by
    rcases four_cases hp with rfl|rfl|rfl|rfl <;> decide
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) hh).trans (top_lower hij hj hbad hp).le

theorem position_fixed {n j p t : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hp : p ∈ indices 8) (ht : t < 8) (hd : top n 8 p ∣ n-t) :
    n % top n 8 p = t := by
  have he : n % top n 8 p = t % top n 8 p := ((Nat.modEq_iff_dvd'
    (by omega : t ≤ n)).mpr hd).symm
  exact he.trans (Nat.mod_eq_of_lt (ht.trans_le (top_eight hij hj hbad hp)))

theorem stable_residue {n j p t r : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hp : p ∈ indices 8) (ht : t < 8) (hd : top n 8 p ∣ n-t)
    (hlo : 8 ≤ p^r) (hhi : p^r ≤ 2^(100*threshold p)) :
    n % p^r = t := by
  have hpr := (mem_filter.mp hp).2
  have hr : r ≤ depth n 8 p := (Nat.pow_le_pow_iff_right hpr.one_lt).mp
    (hhi.trans (top_lower hij hj hbad hp).le)
  rw [← Nat.mod_mod_of_dvd n (show p^r ∣ top n 8 p from pow_dvd_pow p hr),
    position_fixed hij hj hbad hp ht hd]
  exact Nat.mod_eq_of_lt (ht.trans_le hlo)

private theorem small_support_seven {n j p : ℕ}
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hp : p.Prime) (hd : p ∣ Nat.gcd (n.choose 7) (n.choose j)) :
    p ∈ indices 8 := by
  obtain ⟨h7,hj⟩ := Nat.dvd_gcd_iff.mp hd
  have hm : p ∣ n.choose 8 * 8 := by
    rw [show n.choose 8 * 8 = n.choose 7 * (n-7) from Nat.choose_succ_right_eq n 7]
    exact dvd_mul_of_dvd_left h7 _
  refine mem_filter.mpr ⟨mem_range.mpr ?_,hp⟩
  by_contra! h
  have h8 : ¬p ∣ 8 := by
    intro h'
    have := Nat.le_of_dvd (by decide : 0 < 2) (hp.dvd_of_dvd_pow (show p ∣ 2^3 from h'))
    omega
  exact hbad ⟨p,hp,h,Nat.dvd_gcd ((hp.dvd_mul.mp hm).resolve_right h8) hj⟩

/-- Distinct positions in the first seven numerator factors. -/
def previous (pos : ℕ → ℕ) : Finset ℕ := ((indices 8).image pos).erase 7

theorem previous_dvd {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    {pos : ℕ → ℕ} (ht : ∀ p, pos p < 8) (hd : ∀ p, top n 8 p ∣ n-pos p) :
    Nat.gcd (n.choose 7) (n.choose j) ∣ ∏ t ∈ previous pos, (n-t) := by
  let g := Nat.gcd (n.choose 7) (n.choose j)
  have hc := Nat.choose_pos (by omega : 7 ≤ n)
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hc
  have hprod : 0 < ∏ t ∈ previous pos, (n-t) := by
    apply prod_pos
    intro t ht'
    obtain ⟨p,_,rfl⟩ := mem_image.mp (mem_of_mem_erase ht')
    have := ht p
    omega
  apply (Nat.factorization_prime_le_iff_dvd hg.ne' hprod.ne').mp
  intro p hp
  by_cases hpd : p ∣ g
  · have hp' := small_support_seven hbad hp hpd
    have hle : g.factorization p ≤ (n.choose 7).factorization p :=
      Nat.factorization_le_factorization_of_dvd_right (Nat.gcd_dvd_left _ _) hg.ne' hc.ne'
    have hne : pos p ≠ 7 := by
      intro he
      have h0 := choose_no_carry_at_residue hp
        ((position_fixed hij hj hbad hp' (ht p) (hd p)).trans he)
      have h1 := (hp.pow_dvd_iff_le_factorization hg.ne').mp
        (show p^1 ∣ g by simpa only [pow_one] using hpd)
      omega
    have hm : pos p ∈ previous pos :=
      mem_erase.mpr ⟨hne, mem_image_of_mem pos hp'⟩
    have hpow : g.factorization p ≤ depth n 8 p := by
      apply (hle.trans (short_valuation (by omega : 7 < n) hp)).trans
      exact Finset.sup_le fun t h => Finset.le_sup (f := fun x => (n-x).factorization p)
        (range_mono (by decide : 7 ≤ 8) h)
    apply (hp.pow_dvd_iff_le_factorization hprod.ne').mp
    exact ((pow_dvd_pow p hpow).trans (hd p)).trans
      (dvd_prod_of_mem (fun t => n-t) hm)
  · rw [Nat.factorization_eq_zero_of_not_dvd hpd]
    exact Nat.zero_le _

private theorem lower_105 {n k : ℕ} (ha : 105 ≤ k) (hn : 2^k ≤ n) : 2^105 ≤ n :=
  (Nat.pow_le_pow_right (by decide : 0 < 2) ha).trans hn

theorem three_previous {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    {pos : ℕ → ℕ} (ht : ∀ p, pos p < 8) (hd : ∀ p, top n 8 p ∣ n-pos p) :
    3 ≤ (previous pos).card := by
  by_contra! hsmall
  have hprod : 0 < ∏ t ∈ previous pos, (n-t) := by
    apply prod_pos
    intro t ht'
    obtain ⟨p,_,rfl⟩ := mem_image.mp (mem_of_mem_erase ht')
    have := ht p
    omega
  have hg : Nat.gcd (n.choose 7) (n.choose j) ≤ n^2 := calc
    _ ≤ ∏ t ∈ previous pos, (n-t) := Nat.le_of_dvd hprod (previous_dvd hij hj hbad ht hd)
    _ ≤ n^(previous pos).card := Finset.prod_le_pow_card _ _ _ (fun t _ => Nat.sub_le n t)
    _ ≤ n^2 := Nat.pow_le_pow_right (by omega) (by omega)
  have hn := lower_105 (by decide : 105 ≤ 100000000) (large hij hj hbad)
  have hl := Erdos699.Seven.growth (le_trans (by decide) hn) (by omega : 7 < j) hj
  apply hl.not_ge
  exact (Nat.mul_le_mul hn (Nat.pow_le_pow_left hg 11)).trans_eq (by
    rw [← pow_mul, ← pow_succ'])

theorem distinct_of_last {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    {pos : ℕ → ℕ} (ht : ∀ p, pos p < 8) (hd : ∀ p, top n 8 p ∣ n-pos p)
    (hlast : 7 ∈ (indices 8).image pos) : Set.InjOn pos (indices 8) := by
  have hm := three_previous hij hj hbad ht hd
  rw [previous, card_erase_of_mem hlast] at hm
  apply card_image_iff.mp
  have h := card_image_le (s:=indices 8) (f:=pos)
  have hc : (indices 8).card = 4 := by decide +kernel
  omega

end Erdos699.Peaks.Eight
