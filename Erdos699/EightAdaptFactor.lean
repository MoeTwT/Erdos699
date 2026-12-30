module

public import Erdos699.EightAdaptSelect
public import Erdos699.EightSparseAlternative

/-! # Prime powers in an adaptively selected cell

After deleting any prescribed bounded directions, the remaining product
still forces a large prime power. If every such power had a bounded
direction, repeated deletion would give more slopes than primes.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Pencil.Adapt
open Finset Slots Residual Solo
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 1000000000

private theorem large_factor {n E K D k : ℕ} {S : Finset ℕ}
    (hn : 0 < n) (hc : S.card ≤ D) (hexp : k * D * K ≤ E)
    (hl : n^E < (∏ p ∈ S, top n 8 p)^(1000000*K)) :
    ∃ p ∈ S, n^k < (top n 8 p)^1000000 := by
  by_contra! hf
  have h : (∏ p ∈ S, top n 8 p)^1000000 ≤ n^(k*D) := by
    rw [← prod_pow]
    calc
      _ ≤ ∏ _p ∈ S, n^k := prod_le_prod hf
      _ = n^(k*S.card) := by rw [prod_const,← pow_mul]
      _ ≤ n^(k*D) := Nat.pow_le_pow_right hn (Nat.mul_le_mul_left _ hc)
  rw [pow_mul] at hl
  have hu := hl.trans_le (Nat.pow_le_pow_left h K)
  rw [← pow_mul] at hu
  exact hu.not_ge (Nat.pow_le_pow_right hn hexp)

def pool (n k : ℕ) : Finset ℕ :=
  (n.choose 8).primeFactors.filter fun p =>
    8 < p ∧ n^k < (top n 8 p)^1000000 ∧ 2^40 < (n % (top n 8 p)^2) / top n 8 p

def label (n j p : ℕ) : ℕ × ℕ := (slot n p, j % top n 8 p)

theorem mem_pool {n j t s p k : ℕ} (hp : p ∈ cellSet n j t s)
    (hd : 2^40 < (Focus.slope n j p).1) (hq : n^k < (top n 8 p)^1000000) :
    p ∈ pool n k ∧ label n j p = (t,s) := by
  obtain ⟨hf,h8⟩ := mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1
  obtain ⟨_,_,ht,hs⟩ := cell_prime hp
  exact ⟨mem_filter.mpr ⟨hf,h8,hq,(Outer.sparse_row hp hd).1⟩,Prod.ext ht hs⟩

variable {n j t s k : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))

include hij hj hbad

private theorem small_of_large
    (hf : ¬∃ p ∈ cellSet n j t s, 2^40 < (Focus.slope n j p).1 ∧
      n^k < (top n 8 p)^1000000)
    {p : ℕ} (hp : p ∈ cellSet n j t s) (hl : n^k < (top n 8 p)^1000000) :
    Focus.wide (Focus.slope n j p) := by
  have hd : (Focus.slope n j p).1 ≤ 2^40 := le_of_not_gt fun h => hf ⟨p,hp,h,hl⟩
  obtain ⟨ha,hb,_⟩ := Focus.high_spec hij hj hbad hp
  exact ⟨ha,hd,hb.trans hd⟩

theorem outside_product (hh : heavy n j t s) {v w : Dir} (hv : Focus.wide v) (hw : Focus.wide w) :
    n^76715 < (∏ p ∈ Focus.others n j t s v w, top n 8 p)^37000000 := by
  apply (hh v w hv hw).trans_le
  apply Nat.pow_le_pow_left
  apply Nat.le_of_dvd
  · exact prod_pos fun p h => pow_pos (cell_prime (mem_filter.mp h).1).1.pos _
  apply (mass_dvd_unhit n j t s (pair v w)).trans
  apply prod_dvd_prod_of_subset
  intro p hp
  obtain ⟨hc,hf⟩ := mem_filter.mp hp
  obtain ⟨_,_,hco,hd⟩ := Focus.high_spec hij hj hbad hc
  refine mem_filter.mpr ⟨hc,?_,?_⟩
  · rintro rfl
    exact hf (Or.inr ⟨0,by decide,hco,hd⟩)
  rintro rfl
  exact hf (Or.inr ⟨1,by decide,hco,hd⟩)

theorem pair_sparse (hh : heavy n j t s) (hc : (cellSet n j t s).card ≤ 2)
    (hk : k * (cellSet n j t s).card * 37 ≤ 76715) :
    ∃ p ∈ cellSet n j t s, 2^40 < (Focus.slope n j p).1 ∧
      n^k < (top n 8 p)^1000000 := by
  have hn : 0 < n := by omega
  by_contra hf
  have step {v w : Dir} (hv : Focus.wide v) (hw : Focus.wide w) :
      ∃ u ∈ Focus.slopes n j t s, Focus.wide u ∧ u ≠ v ∧ u ≠ w := by
    have hcard : (Focus.others n j t s v w).card ≤ (cellSet n j t s).card := card_filter_le _ _
    obtain ⟨p,hp,hl⟩ := large_factor (E:=76715) (K:=37) hn hcard hk
      (outside_product hij hj hbad hh hv hw)
    obtain ⟨hm,hne⟩ := mem_filter.mp hp
    exact ⟨Focus.slope n j p,mem_image.mpr ⟨p,hm,rfl⟩,small_of_large hij hj hbad hf hm hl,hne⟩
  have h0 : Focus.wide (1,0) := by unfold Focus.wide; decide
  obtain ⟨a,ha,hwa,_⟩ := step h0 h0
  obtain ⟨b,hb,hwb,hba,_⟩ := step hwa hwa
  obtain ⟨c,hc',_,hcb,hca⟩ := step hwb hwa
  have hcard : (Focus.slopes n j t s).card ≤ 2 := card_image_le.trans hc
  exact hcard.not_gt (two_lt_card_iff.mpr ⟨c,b,a,hc',hb,ha,hcb,hca,hba⟩)

theorem power_of_few (hh : heavy n j t s) (hc : (cellSet n j t s).card ≤ 2)
    (hk : k * (cellSet n j t s).card * 37 ≤ 76715) :
    (t,s) ∈ (pool n k).image (label n j) := by
  obtain ⟨p,hp,hd,hq⟩ := pair_sparse hij hj hbad hh hc hk
  have h := mem_pool hp hd hq
  exact mem_image.mpr ⟨p,h.1,h.2⟩

end Erdos699.Peaks.Eight.Quint.Pencil.Adapt
