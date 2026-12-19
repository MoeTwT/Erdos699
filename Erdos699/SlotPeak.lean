module

public import Erdos699.Peaks

/-!
# The actual maximum in the first i numerator factors

A collision of two positions gives a product bounded by n. If all
positions differ, a pigeonhole argument puts one peak into the rising
binomial block. This block can then supply that entire prime power.
-/

@[expose] public section
namespace Erdos699.Peaks.Slots
open Finset

def depth (n i p : ℕ) := (range i).sup fun r => (n-r).factorization p
def top (n i p : ℕ) := p ^ depth n i p
def mass (n i : ℕ) := ∏ p ∈ indices i, top n i p

theorem locate {i : ℕ} (hi : 1 ≤ i) (n p : ℕ) : ∃ t < i, top n i p ∣ n-t := by
  obtain ⟨t,ht,he⟩ := exists_mem_eq_sup (s := range i)
    (by exact ⟨0,mem_range.mpr hi⟩) (fun t => (n-t).factorization p)
  refine ⟨t,mem_range.mp ht,?_⟩
  unfold top depth
  rw [he]
  exact Nat.ordProj_dvd _ _

theorem top_le {n i p : ℕ} (hi : i ≤ 34) (hp : 0 < p) : top n i p ≤ peak n p := by
  apply Nat.pow_le_pow_right hp
  exact Finset.sup_le (fun t ht =>
    le_sup (f := fun r => (n-r).factorization p) (range_mono hi ht))

theorem short_valuation {n i p : ℕ} (hn : i < n) (hp : p.Prime) :
    (n.choose i).factorization p ≤ depth n i p := by
  rw [Nat.factorization_choose hp hn.le (Nat.lt_succ_self (Nat.log p n))]
  have hsub : (Ico 1 (Nat.log p n+1) |>.filter (fun d => p^d ≤ i%p^d + (n-i)%p^d)) ⊆
      Ico 1 (depth n i p+1) := by
    intro d hd
    obtain ⟨hm,hc⟩ := mem_filter.mp hd
    have hd' := (mem_Ico.mp hm).1
    have hq : 1 < p^d := one_lt_pow₀ hp.one_lt (by omega)
    have hr := E699Whole.carry_residue hn.le hq hc
    have hl := Nat.mod_lt (n-i) (show 0 < p^d by omega)
    have ht : n % p^d < i := by have := Nat.mod_le i (p^d); omega
    have hdiv : p^d ∣ n - n%p^d := Nat.dvd_sub_mod n
    have he := (hp.pow_dvd_iff_le_factorization (by omega : n-n%p^d ≠ 0)).mp hdiv
    exact mem_Ico.mpr ⟨hd', Nat.lt_succ_of_le (he.trans
      (le_sup (f := fun u => (n-u).factorization p) (mem_range.mpr ht)))⟩
  simpa only [Nat.card_Ico, Nat.add_sub_cancel] using card_le_card hsub

theorem mass_pos (n i : ℕ) : 0 < mass n i :=
  prod_pos fun _ hp => pow_pos (mem_filter.mp hp).2.pos _

theorem top_dvd_mass {n i p : ℕ} (hp : p ∈ indices i) : top n i p ∣ mass n i :=
  dvd_prod_of_mem (top n i) hp

def rising (n i K : ℕ) := ∏ k ∈ range (K+1), (n-i+k).choose k

theorem top_dvd_rising {n i p K t : ℕ} (hin : i ≤ n) (ht : t < i) (hk : i ≤ t+K)
    (hd : top n i p ∣ n-t) :
    top n i p ∣ rising n i K * K.factorial := by
  have he : n-i+(i-t) = n-t := by omega
  have hchoose : (n-i+(i-t)).choose (i-t) ∣ rising n i K :=
    dvd_prod_of_mem (fun k => (n-i+k).choose k) (mem_range.mpr (by omega : i-t < K+1))
  have hfact : i-t ∣ K.factorial := Nat.dvd_factorial (by omega) (by omega)
  apply hd.trans
  apply dvd_trans _ (mul_dvd_mul hchoose hfact)
  rw [he]
  obtain ⟨u,hu⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i-t ≠ 0)
  obtain ⟨v,hv⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n-t ≠ 0)
  rw [hu,hv,← Nat.add_one_mul_choose_eq]
  exact dvd_mul_right _ _

theorem positions {n i K : ℕ} (hin : i ≤ n) (hi : 1 ≤ i)
    (hcard : i-K < (indices i).card) :
    (∃ p ∈ indices i, top n i p ∣ rising n i K * K.factorial) ∨
    (∃ p ∈ indices i, ∃ q ∈ indices i, p ≠ q ∧ top n i p * top n i q ≤ n) := by
  choose t ht hd using fun p => locate hi n p
  by_cases h : ∃ p ∈ indices i, i ≤ t p + K
  · obtain ⟨p,hp,hk⟩ := h
    exact Or.inl ⟨p,hp,top_dvd_rising hin (ht p) hk (hd p)⟩
  push Not at h
  have hmem : ∀ p ∈ indices i, t p ∈ range (i-K) := by
    intro p hp
    exact mem_range.mpr (by have := h p hp; omega)
  obtain ⟨p,hp,q,hq,hne,heq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (show (range (i-K)).card < (indices i).card by simpa using hcard) hmem
  have hcop : (top n i p).Coprime (top n i q) :=
    ((Nat.coprime_primes (mem_filter.mp hp).2 (mem_filter.mp hq).2).mpr hne).pow _ _
  have hlow := ht p
  have hdiv := hcop.mul_dvd_of_dvd_of_dvd (hd p) (by rw [heq]; exact hd q)
  exact Or.inr ⟨p,hp,q,hq,hne,(Nat.le_of_dvd (by omega : 0 < n-t p) hdiv).trans (by omega)⟩

end Erdos699.Peaks.Slots
