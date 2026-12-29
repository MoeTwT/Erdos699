module

public import Erdos699.EightStrippedSubsets
public import Erdos699.EightTwelveFactors
public import Erdos699.EightLastPrimes

/-!
# Mixed products of the two endpoint rows

The denominator transfer applies to every summand of Vandermonde's
identity. Reducing the total degree by one costs only the gcd at one
point of the last diagonal. At degree seven the first seven positions
still supply ten distinct large primes, and a different residue at the
last position supplies an eleventh.
-/

@[expose] public section
namespace Erdos699

/-- The same reduced quotient divides all the mixed products. -/
theorem mixed_transfer {n j a b : ℕ} (hj : j ≤ n) (ha : a ≤ j) (hb : b ≤ n-j) :
    n.choose (a+b) / Nat.gcd (n.choose (a+b)) (n.choose j) ∣
      j.choose a * (n-j).choose b := by
  have hg := Nat.gcd_pos_of_pos_left (n.choose j) (Nat.choose_pos (by omega : a+b ≤ n))
  apply (Nat.mul_dvd_mul_iff_left hg).mp
  rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _), ← Nat.gcd_mul_right]
  refine Nat.dvd_gcd (dvd_mul_right _ _) ?_
  have he := Nat.choose_mul (n:=n) (show a ≤ a+b by omega)
  rw [Nat.add_sub_cancel_left] at he
  rw [← Nat.mul_assoc, Nat.choose_mul ha, Nat.mul_assoc,
    ← Nat.choose_symm (by omega : j-a ≤ n-a), show n-a-(j-a) = n-j by omega,
    Nat.choose_mul hb, ← Nat.mul_assoc, ← he]
  exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _

/-- Moving one step down from a+b+1 leaves just a single grid gcd. -/
theorem mixed_transfer_pred {n j a b : ℕ} (hj : j ≤ n) (ha : a < j) (hb : b < n-j) :
    n.choose (a+b+1) / Nat.gcd (n.choose (a+b+1)) (n.choose j) ∣
      j.choose a * (n-j).choose b * Nat.gcd (n-(a+b)) (j-a) := by
  let V := n.choose (a+b+1) / Nat.gcd (n.choose (a+b+1)) (n.choose j)
  let M := j.choose a * (n-j).choose b
  have h₁ : V ∣ M * (j-a) := by
    have hd := mixed_transfer hj (show a+1 ≤ j from ha) hb.le
    rw [show a+1+b = a+b+1 by omega] at hd
    unfold M
    rw [Nat.mul_right_comm, ← Nat.choose_succ_right_eq, Nat.mul_right_comm]
    exact dvd_mul_of_dvd_left hd _
  have h₂ : V ∣ M * (n-j-b) := by
    have hd := mixed_transfer hj ha.le (show b+1 ≤ n-j from hb)
    rw [← Nat.add_assoc] at hd
    unfold M
    rw [Nat.mul_assoc, ← Nat.choose_succ_right_eq, ← Nat.mul_assoc]
    exact dvd_mul_of_dvd_left hd _
  rw [← Nat.gcd_mul_left]
  refine Nat.dvd_gcd ?_ h₁
  rw [show n-(a+b) = (j-a)+(n-j-b) by omega, Nat.mul_add]
  exact Nat.dvd_add h₁ h₂

namespace Peaks.Eight
open Finset

set_option maxHeartbeats 1500000

private theorem transfer_large {n j p m : ℕ}
    (hbad : ¬∃ q : ℕ, q.Prime ∧ 8 ≤ q ∧ q ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hp : p.Prime) (h8 : 8 ≤ p) (hd : p ∣ n.choose 8)
    (hm : n.choose 8 / Nat.gcd (n.choose 8) (n.choose j) ∣ m) : p ∣ m := by
  have he := Nat.mul_div_cancel' (Nat.gcd_dvd_left (n.choose 8) (n.choose j))
  rw [← he] at hd
  exact ((hp.dvd_mul.mp hd).resolve_left (fun h => hbad ⟨p,hp,h8,h⟩)).trans hm

/-- For each degree-eight split, all twelve primes come from the same row. -/
theorem mixed_twelve {n j a b : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hab : a+b = 8) :
    12 ≤ ((Nat.gcd (n.choose 8) (j.choose a * (n-j).choose b)).primeFactors.filter
      fun p => 8 ≤ p).card := by
  have hm := mixed_transfer (by omega : j ≤ n) (by omega : a ≤ j) (by omega : b ≤ n-j)
  rw [hab] at hm
  refine (twelve_large_primes hij hj hbad).trans (card_le_card ?_)
  intro p hp
  obtain ⟨hp,h8⟩ := mem_filter.mp hp
  obtain ⟨hp,hd,hn⟩ := Nat.mem_primeFactors.mp hp
  exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,
    Nat.dvd_gcd hd (transfer_large hbad hp h8 hd hm),
    (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hn)).ne'⟩,h8⟩

/-- Counting on arbitrary prefixes also works when the denominator is
removed from the descending product before the large primes are selected. -/
theorem prefix_large {n j w : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hw : w ≤ 8) : 2*w ≤ ((n.choose w).primeFactors.filter fun p => 8 ≤ p).card + 4 := by
  have hd : n.descFactorial w ∣ 210^7 * n.choose w := by
    rw [Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.mul_dvd_mul ((Nat.factorial_dvd_factorial hw).trans
      (by decide : Nat.factorial 8 ∣ 210^7)) (dvd_refl _)
  rw [Nat.descFactorial_eq_prod_range] at hd
  have hs := stripped_common_multiple hij hj hbad (range_mono hw) (by decide : 7 < 1500007)
    (Nat.choose_pos (by omega : w ≤ n)) (fun t ht => (dvd_prod_of_mem (fun u => n-u) ht).trans hd)
  rw [card_range] at hs
  have hsmall := two_mul_card_le (i:=8)
    (s:=(n.choose w).primeFactors.filter fun p => ¬8 ≤ p) (by
      intro p hp
      exact ⟨Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1, lt_of_not_ge (mem_filter.mp hp).2⟩)
  have hc := card_filter_add_card_filter_not (s:=(n.choose w).primeFactors) (fun p => 8 ≤ p)
  omega

private theorem avoid_last {n j a : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (ha : a ≤ 7) :
    ∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ n-7 ∧ ¬p ∣ j-a := by
  have hs := CyclicEight.no_last_position (by decide : 7 ≤ 8) hij hj hbad (le_refl 3) (by decide)
  change n % 8 ≤ 6 ∧ n % 27 ≤ 6 ∧ n % 125 ≤ 6 ∧ n % 343 ≤ 6 at hs
  have hf : 7 ∉ ({n % 8, n % 27, n % 125, n % 343} : Finset ℕ) := by
    simp only [mem_insert, mem_singleton]
    omega
  obtain ⟨p,hp,hr,hne⟩ := unoccupied_other hij hj hbad (by decide : 7 < 8) hf ha
  obtain ⟨hp,h8⟩ := mem_filter.mp hp
  obtain ⟨hp,hd,hn⟩ := Nat.mem_primeFactors.mp hp
  refine ⟨p,hp,h8,hd,fun h => hne ?_⟩
  have hepos : 0 < (n-7).factorization p := (hp.dvd_iff_one_le_factorization hn).mp hd
  have hpw := dvd_pow_self p hepos.ne'
  have he : j % p = a :=
    Eq.trans ((Nat.modEq_iff_dvd' (by omega : a ≤ j)).mpr h).symm (Nat.mod_eq_of_lt (by omega))
  rwa [← Nat.mod_mod_of_dvd j hpw, Nat.mod_eq_of_lt (by omega :
    j % p^(n-7).factorization p < p)] at he

private theorem prefix_separate {n p w : ℕ} (hn : w ≤ n) (hp : p.Prime) (hw : w < p)
    (hd : p ∣ n.choose w) : ¬p ∣ n-w := by
  have h := dvd_mul_of_dvd_right hd (Nat.factorial w)
  rw [← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range] at h
  obtain ⟨t,ht,hd'⟩ := (hp.prime.dvd_finsetProd_iff _).mp h
  have htw := mem_range.mp ht
  intro hlast
  have := Nat.le_of_dvd (by omega : 0 < n-t-(n-w)) (Nat.dvd_sub hd' hlast)
  omega

private theorem eight_of_product {n p e : ℕ} (hp : p.Prime) (h8 : 8 ≤ p)
    (hd : p^e ∣ n.choose 7 * (n-7)) : p^e ∣ n.choose 8 := by
  have hn : ¬p ∣ 8 := by
    intro h
    have := Nat.le_of_dvd (by decide : 0 < 8) h
    have : p = 8 := by omega
    subst p
    exact absurd hp (by decide)
  rw [← Nat.choose_succ_right_eq] at hd
  exact ((hp.coprime_iff_not_dvd.mpr hn).pow_left e).dvd_of_dvd_mul_right hd

/-- A large prime power in the last slot occurs in seven of the eight
degree-seven products. In the remaining product even its base is absent. -/
theorem mixed_last_power {n j p e : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ q : ℕ, q.Prime ∧ 8 ≤ q ∧ q ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hp : p.Prime) (h8 : 8 ≤ p) (he : 0 < e) (hd : p^e ∣ n-7) :
    j % p ≤ 7 ∧ ∀ a b : ℕ, a+b = 7 →
      (a = j % p → ¬p ∣ j.choose a * (n-j).choose b) ∧
      (a ≠ j % p → p^e ∣ j.choose a * (n-j).choose b) := by
  have hp7 := (dvd_pow_self p he.ne').trans hd
  have hp8 := eight_of_product hp h8 (dvd_mul_of_dvd_right hd (n.choose 7))
  have h8' := (dvd_pow_self p he.ne').trans hp8
  have hnj : ¬p ∣ n.choose j := fun h => hbad ⟨p,hp,h8,Nat.dvd_gcd h8' h⟩
  have hn : n % p = 7 :=
    Eq.trans ((Nat.modEq_iff_dvd' (by omega : 7 ≤ n)).mpr hp7).symm (Nat.mod_eq_of_lt h8)
  constructor
  · by_contra! h
    exact hnj (E699B3.dvd_choose_of_digit (e:=1) hp (by omega) (by decide)
      (by rw [pow_one,hn]; exact h))
  intro a b hab
  constructor
  · intro ha hm
    have hja : p ∣ j-a := by rw [ha]; exact Nat.dvd_sub_mod j
    have hkb : p ∣ n-j-b := by
      rw [show n-j-b = (n-7)-(j-a) by omega]
      exact Nat.dvd_sub hp7 hja
    rcases hp.dvd_mul.mp hm with h|h
    · exact prefix_separate (by omega) hp (by omega) h hja
    · exact prefix_separate (by omega) hp (by omega) h hkb
  · intro ha
    have hnG : ¬p ∣ Nat.gcd (n.choose 8) (n.choose j) :=
      fun h => hnj (h.trans (Nat.gcd_dvd_right _ _))
    have hV : p^e ∣ n.choose 8 / Nat.gcd (n.choose 8) (n.choose j) := by
      apply ((hp.coprime_iff_not_dvd.mpr hnG).pow_left e).dvd_of_dvd_mul_left
      rwa [Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]
    have hng : ¬p ∣ Nat.gcd (n-7) (j-a) := by
      intro h
      apply ha
      exact (Nat.mod_eq_of_lt (by omega : a < p)).symm.trans
        ((Nat.modEq_iff_dvd' (by omega : a ≤ j)).mpr (h.trans (Nat.gcd_dvd_right _ _)))
    have hm := mixed_transfer_pred (by omega : j ≤ n) (by omega : a < j) (by omega : b < n-j)
    rw [hab] at hm
    exact ((hp.coprime_iff_not_dvd.mpr hng).pow_left e).dvd_of_dvd_mul_right (hV.trans hm)

private theorem mixed_prefix {n j a b : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hab : a+b = 7) :
    ((n.choose 7).primeFactors.filter fun p => 8 ≤ p) ⊆
      ((Nat.gcd (n.choose 8) (j.choose a * (n-j).choose b)).primeFactors.filter fun p => 8 ≤ p) := by
  have hm := mixed_transfer_pred (by omega : j ≤ n) (by omega : a < j) (by omega : b < n-j)
  rw [hab] at hm
  intro p hp
  obtain ⟨hp,h8⟩ := mem_filter.mp hp
  obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hp
  have hne : ¬p ∣ Nat.gcd (n-7) (j-a) := fun h => prefix_separate (by omega) hp h8 hd
    (h.trans (Nat.gcd_dvd_left _ _))
  have hd8 : p ∣ n.choose 8 := by
    simpa only [pow_one] using eight_of_product (e:=1) hp h8
      (by rw [pow_one]; exact dvd_mul_of_dvd_left hd _)
  have hdm := (hp.dvd_mul.mp (transfer_large hbad hp h8 hd8 hm)).resolve_right hne
  exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,Nat.dvd_gcd hd8 hdm,
    (Nat.gcd_pos_of_pos_left _ (Nat.choose_pos (by omega))).ne'⟩,h8⟩

/-- Apart from two possible splits, twelve distinct large primes still
divide each degree-seven product. The two exceptions each retain eleven. -/
theorem mixed_seven_profile {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j)) :
    ∃ u v : ℕ, u ≤ 7 ∧ v ≤ 7 ∧ u ≠ v ∧ ∀ a b : ℕ, a+b = 7 →
      (if a = u ∨ a = v then 11 else 12) ≤
        ((Nat.gcd (n.choose 8) (j.choose a * (n-j).choose b)).primeFactors.filter
          fun p => 8 ≤ p).card := by
  let S := (n.choose 7).primeFactors.filter fun p => 8 ≤ p
  have hs : 10 ≤ S.card := by
    have := prefix_large hij hj hbad (by decide : 7 ≤ 8)
    unfold S
    omega
  obtain ⟨p,hp,h8p,hdp⟩ := interval_prime hij hj hbad (by decide : 7 < 8)
  have hu := mixed_last_power (e:=1) hij hj hbad hp h8p (by decide) (by rwa [pow_one])
  obtain ⟨q,hq,h8q,hdq,havoid⟩ := avoid_last hij hj hbad hu.1
  have hv := mixed_last_power (e:=1) hij hj hbad hq h8q (by decide) (by rwa [pow_one])
  have huv : j % p ≠ j % q := by
    intro h
    apply havoid
    rw [h]
    exact Nat.dvd_sub_mod j
  have hps : p ∉ S := fun h => prefix_separate (by omega) hp h8p
    (Nat.dvd_of_mem_primeFactors (mem_filter.mp h).1) hdp
  have hqs : q ∉ S := fun h => prefix_separate (by omega) hq h8q
    (Nat.dvd_of_mem_primeFactors (mem_filter.mp h).1) hdq
  refine ⟨j%p,j%q,hu.1,hv.1,huv,?_⟩
  intro a b hab
  let T := (Nat.gcd (n.choose 8) (j.choose a * (n-j).choose b)).primeFactors.filter
    fun r => 8 ≤ r
  have hST : S ⊆ T := mixed_prefix hij hj hbad hab
  have mem {r : ℕ} (hr : r.Prime) (h8 : 8 ≤ r) (hd : r ∣ n-7)
      (hm : r^1 ∣ j.choose a * (n-j).choose b) : r ∈ T := by
    have h8' := eight_of_product (e:=1) hr h8
      (by rw [pow_one]; exact dvd_mul_of_dvd_right hd (n.choose 7))
    rw [pow_one] at h8' hm
    exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hr,Nat.dvd_gcd h8' hm,
      (Nat.gcd_pos_of_pos_left _ (Nat.choose_pos (by omega))).ne'⟩,h8⟩
  have hpt (h : a ≠ j%p) : p ∈ T := mem hp h8p hdp ((hu.2 a b hab).2 h)
  have hqt (h : a ≠ j%q) : q ∈ T := mem hq h8q hdq ((hv.2 a b hab).2 h)
  split
  · rename_i he
    rcases he with he|he
    · have hc := card_le_card (insert_subset (hqt (by omega)) hST)
      rw [card_insert_of_notMem hqs] at hc
      change 11 ≤ T.card
      omega
    · have hc := card_le_card (insert_subset (hpt (by omega)) hST)
      rw [card_insert_of_notMem hps] at hc
      change 11 ≤ T.card
      omega
  · rename_i he
    have hpq : p ∉ insert q S := by
      rw [mem_insert]
      exact not_or.mpr ⟨fun h => huv (by rw [h]),hps⟩
    have hc := card_le_card (insert_subset (hpt (by omega)) (insert_subset (hqt (by omega)) hST))
    rw [card_insert_of_notMem hpq, card_insert_of_notMem hqs] at hc
    change 12 ≤ T.card
    omega

theorem mixed_eleven {n j a b : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hab : a+b = 7) :
    11 ≤ ((Nat.gcd (n.choose 8) (j.choose a * (n-j).choose b)).primeFactors.filter
      fun p => 8 ≤ p).card := by
  obtain ⟨_,_,_,_,_,h⟩ := mixed_seven_profile hij hj hbad
  exact le_trans (by split <;> decide) (h a b hab)

end Peaks.Eight

open Peaks.Eight

/-- A single split furnishes a sufficient test at all indices from seven. -/
theorem sparse_mixed_ge_seven {n i j a b : ℕ} (hi : 7 ≤ i) (hij : i < j) (hj : j ≤ n/2)
    (hw : a+b = 7 ∨ a+b = 8)
    (hs : ((j.choose a * (n-j).choose b).primeFactors.filter fun p => 8 ≤ p).card < a+b+4) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) := by
  by_contra hbad
  obtain rfl := failure_ge_seven hi hij hj hbad
  apply hs.not_ge
  have hm : 0 < j.choose a * (n-j).choose b :=
    Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))
  have h : a+b+4 ≤ ((Nat.gcd (n.choose 8) (j.choose a * (n-j).choose b)).primeFactors.filter
      fun p => 8 ≤ p).card := by
    rcases hw with hw|hw
    · rw [hw]
      exact mixed_eleven hij hj hbad hw
    · rw [hw]
      exact mixed_twelve hij hj hbad hw
  exact h.trans (Finset.card_le_card (Finset.filter_subset_filter _ (Nat.primeFactors_mono
    (Nat.gcd_dvd_right _ _) hm.ne')))

end Erdos699
