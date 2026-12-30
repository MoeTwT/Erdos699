module

public import Erdos699.EightTrioSlopes

/-! # A large prime power with a large reduced denominator

After deleting any prescribed bounded directions, the remaining product
still forces a large prime power. If every such power had a bounded
direction, repeated deletion would give more slopes than primes.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Pencil.Outer
open Finset Slots Residual Solo
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 1000000000

private theorem large_factor {n E K D : ℕ} {S : Finset ℕ}
    (hn : 0 < n) (hc : S.card ≤ D) (hexp : 1633 * D * K ≤ E)
    (hl : n^E < (∏ p ∈ S, top n 8 p)^(1000000*K)) :
    ∃ p ∈ S, n^1633 < (top n 8 p)^1000000 := by
  by_contra! hf
  have h : (∏ p ∈ S, top n 8 p)^1000000 ≤ n^(1633*D) := by
    rw [← prod_pow]
    calc
      _ ≤ ∏ _p ∈ S, n^1633 := prod_le_prod hf
      _ = n^(1633*S.card) := by rw [prod_const,← pow_mul]
      _ ≤ n^(1633*D) := Nat.pow_le_pow_right hn (Nat.mul_le_mul_left _ hc)
  rw [pow_mul] at hl
  have hu := hl.trans_le (Nat.pow_le_pow_left h K)
  rw [← pow_mul] at hu
  exact hu.not_ge (Nat.pow_le_pow_right hn hexp)

variable {n j t s : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))

include hij hj hbad

private theorem small_of_large
    (hf : ¬∃ p ∈ cellSet n j t s, 2^40 < (Focus.slope n j p).1 ∧
      n^1633 < (top n 8 p)^1000000)
    {p : ℕ} (hp : p ∈ cellSet n j t s) (hl : n^1633 < (top n 8 p)^1000000) :
    Focus.wide (Focus.slope n j p) := by
  have hd : (Focus.slope n j p).1 ≤ 2^40 := le_of_not_gt fun h => hf ⟨p,hp,h,hl⟩
  obtain ⟨ha,hb,_⟩ := Focus.high_spec hij hj hbad hp
  exact ⟨ha,hd,hb.trans hd⟩

theorem pair_sparse (hh : Focus.heavy n j t s) (hc : (cellSet n j t s).card ≤ 2) :
    ∃ p ∈ cellSet n j t s, 2^40 < (Focus.slope n j p).1 ∧
      n^1633 < (top n 8 p)^1000000 := by
  have hn : 0 < n := by omega
  by_contra hf
  have step {v w : Dir} (hv : Focus.wide v) (hw : Focus.wide w) :
      ∃ u ∈ Focus.slopes n j t s, Focus.wide u ∧ u ≠ v ∧ u ≠ w := by
    have hcard : (Focus.others n j t s v w).card ≤ 2 := (card_filter_le _ _).trans hc
    obtain ⟨p,hp,hl⟩ := large_factor (E:=76715) (K:=21) hn hcard (by decide)
      (Focus.outside_product hij hj hbad hh hv hw)
    obtain ⟨hm,hne⟩ := mem_filter.mp hp
    exact ⟨Focus.slope n j p,mem_image.mpr ⟨p,hm,rfl⟩,small_of_large hij hj hbad hf hm hl,hne⟩
  have h0 : Focus.wide (1,0) := by unfold Focus.wide; decide
  obtain ⟨a,ha,hwa,_⟩ := step h0 h0
  obtain ⟨b,hb,hwb,hba,_⟩ := step hwa hwa
  obtain ⟨c,hc',_,hcb,hca⟩ := step hwb hwa
  have hcard : (Focus.slopes n j t s).card ≤ 2 := card_image_le.trans hc
  exact hcard.not_gt (two_lt_card_iff.mpr ⟨c,b,a,hc',hb,ha,hcb,hca,hba⟩)

theorem trio_sparse (hh : Trio.heavy n j t s) (hc : (cellSet n j t s).card ≤ 3) :
    ∃ p ∈ cellSet n j t s, 2^40 < (Focus.slope n j p).1 ∧
      n^1633 < (top n 8 p)^1000000 := by
  have hn : 0 < n := by omega
  by_contra hf
  have step {v w z : Dir} (hv : Focus.wide v) (hw : Focus.wide w) (hz : Focus.wide z) :
      ∃ u ∈ Focus.slopes n j t s, Focus.wide u ∧ u ≠ v ∧ u ≠ w ∧ u ≠ z := by
    have hcard : (Trio.others n j t s v w z).card ≤ 3 := (card_filter_le _ _).trans hc
    obtain ⟨p,hp,hl⟩ := large_factor (E:=117613) (K:=24) hn hcard (by decide)
      (Trio.outside_product hij hj hbad hh hv hw hz)
    obtain ⟨hm,hne⟩ := mem_filter.mp hp
    exact ⟨Focus.slope n j p,mem_image.mpr ⟨p,hm,rfl⟩,small_of_large hij hj hbad hf hm hl,hne⟩
  have h0 : Focus.wide (1,0) := by unfold Focus.wide; decide
  obtain ⟨a,ha,hwa,_⟩ := step h0 h0 h0
  obtain ⟨b,hb,hwb,hba,_⟩ := step hwa hwa hwa
  obtain ⟨c,hc',hwc,hcb,hca,_⟩ := step hwb hwa hwa
  obtain ⟨d,hd,_,hdc,hdb,hda⟩ := step hwc hwb hwa
  have hcard : (Focus.slopes n j t s).card ≤ 3 := card_image_le.trans hc
  exact hcard.not_gt (three_lt_card_iff.mpr ⟨d,c,b,a,hd,hc',hb,ha,hdc,hdb,hda,hcb,hca,hba⟩)

end Erdos699.Peaks.Eight.Quint.Pencil.Outer
