module

public import Erdos699.Eight025Seventeen
public import Erdos699.EightTotalFactors

/-!
# Loss of residue points under a mixed product

A large prime at (t,s) can fail to divide the product with indices
(a,b) only if a ≤ s and b ≤ t-s. The set of possible losses is thus
a triangle. We count each point just once even if many primes share it.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight
open Finset ShortSpan Conic025

set_option Elab.async false
set_option maxHeartbeats 1800000

theorem fifteen_marks {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j)) :
    15 ≤ markCount n j := by
  let S := freeSet (residues n 3)
  let P := S.filter fun t => (marks n j t).card ≤ 2
  have hs : S ⊆ range 8 := sdiff_subset
  have h4 : S.card = 4 := (free_orders hij hj hbad).1
  have h2 (t : ℕ) (ht : t ∈ S) := two_marks hij hj hbad (mem_freeSet ht).1 (mem_freeSet ht).2
  have h1 : P.card ≤ 1 := by
    apply card_le_one.mpr
    intro t ht u hu
    obtain ⟨ht,hct⟩ := mem_filter.mp ht
    obtain ⟨hu,hcu⟩ := mem_filter.mp hu
    by_contra hne
    exact free_not_both_paid hij hj hbad ht hu hne ((h2 t ht).2 hct) ((h2 u hu).2 hcu)
  have h3 : 3 ≤ (S \ P).card := by
    rw [card_sdiff_of_subset (show P ⊆ S from filter_subset _ _)]
    omega
  have hb : ∀ t ∈ range 8,
      1 + (if t ∈ S then 1 else 0) + (if t ∈ S \ P then 1 else 0) ≤ (marks n j t).card := by
    intro t ht
    by_cases hm : t ∈ S
    · have := (h2 t hm).1
      simp only [P,mem_sdiff,mem_filter,hm,true_and,ite_true]
      split <;> omega
    simp [hm,one_mark hij hj hbad (mem_range.mp ht)]
  have count (T : Finset ℕ) (ht : T ⊆ range 8) :
      (∑ t ∈ range 8, if t ∈ T then 1 else (0:ℕ)) = T.card := by
    rw [sum_boole, filter_mem_eq_inter, inter_eq_right.mpr ht, Nat.cast_id]
  have h := sum_le_sum hb
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,card_range,
    count S hs,count _ (sdiff_subset.trans hs)] at h
  exact le_trans (by omega) h

def mixedPrimes (n j a b : ℕ) : Finset ℕ :=
  (Nat.gcd (n.choose 8) (j.choose a * (n-j).choose b)).primeFactors.filter fun p => 8 ≤ p

theorem mark_loss_row {n j a b t : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hab : a+b ≤ 8) (ht : t < 8) :
    (marks n j t).card ≤ ((mixedPrimes n j a b).filter fun p => n%p = t).card + (t+1-(a+b)) := by
  let T := (mixedPrimes n j a b).filter fun p => n%p = t
  let L := (range (t+1-(a+b))).image fun k => a+k
  have hsub : marks n j t ⊆ (T.image fun p => j%p) ∪ L := by
    intro s hs
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hs
    obtain ⟨hp,h8⟩ := mem_filter.mp hp
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hp
    have hp8 : 8 < p := lt_of_le_of_ne h8 (by rintro rfl; exact absurd hp (by decide))
    have hr : n % p = t :=
      Eq.trans ((Nat.modEq_iff_dvd' (by omega : t ≤ n)).mpr hd).symm (Nat.mod_eq_of_lt (by omega))
    have hd8 : p ∣ n.choose 8 := by
      apply E699B3.dvd_choose_of_digit (e:=1) hp (by omega) (by decide)
      rwa [pow_one,hr,Nat.mod_eq_of_lt hp8]
    by_cases hm : p ∣ j.choose a * (n-j).choose b
    · exact mem_union_left _ (mem_image.mpr ⟨p,mem_filter.mpr ⟨mem_filter.mpr
        ⟨Nat.mem_primeFactors.mpr ⟨hp,Nat.dvd_gcd hd8 hm,
        (Nat.gcd_pos_of_pos_left _ (Nat.choose_pos (by omega))).ne'⟩,h8⟩,hr⟩,rfl⟩)
    have hs : j%p ≤ t := by
      by_contra! h
      apply hbad
      refine ⟨p,hp,h8,Nat.dvd_gcd hd8 ?_⟩
      apply E699B3.dvd_choose_of_digit (e:=1) hp (by omega) (by decide)
      rwa [pow_one,hr]
    have hn : (n-j)%p = t-j%p := by
      have h : n%p = ((n-j)%p+j%p)%p := by
        rw [← Nat.add_mod,Nat.sub_add_cancel (by omega : j ≤ n)]
      have h1 := Nat.mod_lt (n-j) hp.pos
      rw [hr] at h
      by_cases hl : (n-j)%p+j%p < p
      · rw [Nat.mod_eq_of_lt hl] at h
        omega
      rw [Nat.mod_eq_sub_mod (by omega : p ≤ (n-j)%p+j%p),
        Nat.mod_eq_of_lt (by omega : (n-j)%p+j%p-p < p)] at h
      omega
    have ha : a ≤ j%p := by
      by_contra! h
      apply hm
      apply dvd_mul_of_dvd_left
      apply E699B3.dvd_choose_of_digit (e:=1) hp (by omega) (by decide)
      rwa [pow_one,Nat.mod_eq_of_lt (by omega : a < p)]
    have hb : b ≤ (n-j)%p := by
      by_contra! h
      apply hm
      apply dvd_mul_of_dvd_right
      apply E699B3.dvd_choose_of_digit (e:=1) hp (by omega) (by decide)
      rwa [pow_one,Nat.mod_eq_of_lt (by omega : b < p)]
    exact mem_union_right _ (mem_image.mpr ⟨j%p-a,mem_range.mpr (by omega),by omega⟩)
  exact (card_le_card hsub).trans ((card_union_le ..).trans
    (Nat.add_le_add card_image_le (card_image_le.trans (card_range _).le)))

def triangleLoss (k : ℕ) := ∑ t ∈ range 8, (t+1-k)

theorem mixed_marks {n j a b : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hab : a+b ≤ 8) :
    markCount n j ≤ (mixedPrimes n j a b).card + triangleLoss (a+b) := by
  have h := sum_le_sum (s:=range 8) fun t ht => mark_loss_row hij hj hbad hab (mem_range.mp ht)
  rw [sum_add_distrib,sum_card_fiberwise_eq_card_filter _ (range 8) (fun p => n%p)] at h
  exact h.trans (Nat.add_le_add_right (card_filter_le _ _) _)

end Erdos699.Peaks.Eight
