module

public import Erdos699.EightBlockJoint
public import Erdos699.EightBlockHarmonic

/-! # Constant second blocks require many primes

Every prime of (n-3)/2 belongs to one of the four cells at offset
three. The reciprocal sum and the count of the other labels restrict
the possibility that every second block has the same value.
-/

@[expose] public section
namespace Erdos699.BlockSum
open Finset PascalBlock Peaks Peaks.Slots Peaks.Eight Peaks.Eight.Residual
open Peaks.Eight.Quint Peaks.Eight.Quint.Pencil
set_option Elab.async false
set_option maxHeartbeats 2800000

def thirdCells : Finset (ℕ × ℕ) := (range 4).image fun s => (3,s)

variable {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩)
include hij hj hbad hr

theorem row_count :
    (oddThird n).primeFactors.card + 27 ≤ (n.choose 8).primeFactors.card := by
  have ht : thirdCells.card = 4 := by decide +kernel
  have hs : (oddThird n).primeFactors ⊆
      thirdCells.biUnion fun z => cellSet n j z.1 z.2 := by
    intro p hmem
    obtain ⟨hp,hp8,_⟩ := prime_info hr hmem
    have hd : p ∣ n-3 := by
      rw [show n-3 = 2 * oddThird n by have := decompose (by omega) hr; omega]
      exact dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hmem) _
    have hnp : n % p = 3 :=
      Eq.trans ((Nat.modEq_iff_dvd' (by omega : 3 ≤ n)).mpr hd).symm (Nat.mod_eq_of_lt (by omega))
    have hc : p ∣ n.choose 8 := by
      apply E699B3.dvd_choose_of_digit (e := 1) hp (by omega) (by decide)
      rw [pow_one,hnp,Nat.mod_eq_of_lt hp8]
      decide
    have hn := Nat.choose_ne_zero (by omega : 8 ≤ n)
    have he : 0 < depth n 8 p :=
      ((hp.dvd_iff_one_le_factorization hn).mp hc).trans (short_valuation (by omega : 8 < n) hp)
    have hq : p ∣ top n 8 p := dvd_pow_self _ he.ne'
    have hl := slot_lt n p
    have hslot : slot n p = 3 := by
      have hz : n % p = slot n p := by
        rw [← Nat.mod_mod_of_dvd n hq]
        exact Nat.mod_eq_of_lt (hl.trans hp8)
      exact hz.symm.trans hnp
    have hjt := (LiftDigit.label_of_top hij hj hbad hp hp8 hl (slot_dvd n p) he).2.1
    rw [hslot] at hjt
    refine mem_biUnion.mpr ⟨(3,j % top n 8 p),mem_image.mpr ⟨_,mem_range.mpr
      (Nat.lt_succ_of_le hjt),rfl⟩,?_⟩
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨hp,hc,hn⟩,hp8⟩,hslot⟩,rfl⟩
  have hc := (card_le_card hs).trans card_biUnion_le
  have hb := Adapt.count_bound hij hj hbad thirdCells
  have hm := twenty_seven_strong_5102 hij hj hbad hr
  omega

theorem constant_requires_twelve {D : ℕ} (he : ∀ p ∈ (oddThird n).primeFactors, digit n p = D) :
    12 ≤ (oddThird n).primeFactors.card := by
  have hs := at_least_two hij hj hbad hr
  obtain ⟨p,hp⟩ := card_pos.mp (by omega : 0 < (oddThird n).primeFactors.card)
  have hD := (digit_pos (by omega) hr hp).trans_eq (he p hp)
  obtain ⟨h,hl⟩ := block_constraints hij hj hbad hr hD (fun _ => 1)
    (fun p hp => by rw [one_mul,he p hp])
  by_contra! hu
  have hm : 0 < oddThird n := by unfold oddThird; omega
  have ht := harmonic_lt (S:=(oddThird n).primeFactors) hm (power (oddThird n))
    (fun _ hp => prime_info hr hp) (by omega)
  apply impossible h hl
  simpa only [total,one_mul] using ht

theorem constant_requires_thirty_nine {D : ℕ}
    (he : ∀ p ∈ (oddThird n).primeFactors, digit n p = D) :
    39 ≤ (n.choose 8).primeFactors.card :=
  (Nat.add_le_add_right (constant_requires_twelve hij hj hbad hr he) 27).trans
    (row_count hij hj hbad hr)

omit hbad in
theorem constant_exclusion {D : ℕ} (he : ∀ p ∈ (oddThird n).primeFactors, digit n p = D)
    (hc : (oddThird n).primeFactors.card < 12 ∨ (n.choose 8).primeFactors.card < 39) :
    ∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j) := by
  by_contra hf
  exact hc.elim (fun h => h.not_ge (constant_requires_twelve hij hj hf hr he))
    (fun h => h.not_ge (constant_requires_thirty_nine hij hj hf hr he))

end Erdos699.BlockSum
