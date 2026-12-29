module

public import Erdos699.EightSoloPrimeStrongDefs
public import Erdos699.Eight025MarkProduct
public import Erdos699.Eight025FullCaps
import all Erdos699.Eight025FullCaps

/-!
# A single small strong mark forces a large peak

On an occupied row, the large prime powers are covered by the product
over the actual marks. Removing the single strong mark leaves at most
t weak marks. The other small primes have already been paid for by 420.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Solo
open Finset Slots Nine Residual ShortSpan Quartic025

set_option Elab.async false
set_option exponentiation.threshold 1000000000
set_option maxHeartbeats 1500000

variable {n j t p : ℕ}

/-- The local hypothesis needed at an occupied row of total order one. -/
def smallSingleton (n j t : ℕ) : Prop :=
  ∃ s, strongMarks n j t = {s} ∧ (Nat.gcd (n-t) (j-s))^1000000 < n^242000

private theorem singleton_product (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (ht : t < 8) (hu : smallSingleton n j t) :
    (∏ u ∈ marks n j t, Nat.gcd (n-t) (j-u))^1000000 ≤ n^(242000 + 1997*t) := by
  obtain ⟨s,he,hsmall⟩ := hu
  have hs : s ∈ marks n j t :=
    (mem_filter.mp (show s ∈ strongMarks n j t by rw [he]; exact mem_singleton_self s)).1
  have hsub : marks n j t ⊆ range (t+1) :=
    fun _ hu => mem_range.mpr (Nat.lt_succ_of_le (mark_le hij hj hbad ht hu))
  have hc : ((marks n j t).erase s).card ≤ t := by
    rw [card_erase_of_mem hs]
    have := (card_le_card hsub).trans (card_range _).le
    omega
  rw [← prod_pow, ← mul_prod_erase _ _ hs, pow_add]
  refine Nat.mul_le_mul hsmall.le ?_
  calc
    _ ≤ ∏ _u ∈ (marks n j t).erase s, n^1997 := by
      apply prod_le_prod
      intro u hu
      obtain ⟨hne,hm⟩ := mem_erase.mp hu
      apply le_of_not_gt
      intro hg
      have h : u ∈ strongMarks n j t := mem_filter.mpr ⟨hm,hg⟩
      rw [he] at h
      exact hne (mem_singleton.mp h)
    _ = n^(1997*((marks n j t).erase s).card) := by rw [prod_const,← pow_mul]
    _ ≤ n^(1997*t) := Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ hc)

private theorem peak_level {a Z : ℕ} (ha : 0 < a) (hk : 840 ≤ a^10)
    (hn : a^100000000 ≤ n) (hn1 : 1 < n) (hd : n ≤ 840 * top n 9 p * Z)
    (hz : Z^1000000 ≤ n^(242000 + 1997*t)) :
    758000 - 1997*t - 2 ≤ low 9 1000000 n p := by
  have h840 : 840^1000000 ≤ n^1 := by
    rw [pow_one]
    apply (Nat.pow_le_pow_left hk 1000000).trans
    rw [← pow_mul]
    exact (Nat.pow_le_pow_right ha (by decide : 10*1000000 ≤ 100000000)).trans hn
  have hP : top n 9 p ^ 1000000 ≤ n ^ levelAt 9 1000000 n p := Nat.le_pow_clog hn1 _
  have h := Nat.pow_le_pow_left hd 1000000
  rw [mul_pow, mul_pow] at h
  have h' := h.trans (Nat.mul_le_mul (Nat.mul_le_mul h840 hP) hz)
  rw [← pow_add, ← pow_add] at h'
  have hc := (Nat.pow_le_pow_iff_right hn1).mp h'
  clear * - hc
  unfold low
  omega

/-- The level in the nine-entry window loses one unit to 840 and one
to the convention of subtracting one from the ceiling. -/
theorem occupied_singleton_level (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩) (hp : p ∈ indices 8) (hslot : slot n p = t)
    (hu : smallSingleton n j t) :
    758000 - 1997*t - 2 ≤ low 9 1000000 n p := by
  have ht : t < 8 := hslot ▸ slot_lt n p
  have hw : Three.placement (Quad.pack (slot n)) := by
    rw [slot_pack hij hj hbad]
    exact Or.inr (Or.inl hr)
  have hpeak (q : ℕ) (hq : q ∈ indices 8) (he : slot n q = t) :
      top n 8 q ∣ top n 9 p := by
    obtain rfl := Quartic025.distinct hw hp hq (hslot.trans he.symm)
    apply pow_dvd_pow
    exact Finset.sup_le fun s hs => le_sup (f:=fun r => (n-r).factorization p)
      (range_mono (by decide : 8 ≤ 9) hs)
  let Z := ∏ u ∈ marks n j t, Nat.gcd (n-t) (j-u)
  have hZ : 0 < Z := prod_pos fun _ _ => Nat.gcd_pos_of_pos_left _ (by omega)
  have hP : 0 < top n 9 p := pow_pos (mem_filter.mp hp).2.pos _
  have hd : n-t ≤ 420 * top n 9 p * Z :=
    Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos (by decide) hP) hZ)
      (marks_product_dvd hij hj hbad ht hpeak)
  apply peak_level (by decide : 0 < 2) (by decide) (large hij hj hbad) (by omega) _
    (singleton_product hij hj hbad ht hu)
  change n ≤ 840 * top n 9 p * Z
  rw [show 840 = 2*420 by decide, Nat.mul_assoc 2, Nat.mul_assoc 2]
  exact (show n ≤ 2*(n-t) by omega).trans (Nat.mul_le_mul_left _ hd)

end Erdos699.Peaks.Eight.Solo
