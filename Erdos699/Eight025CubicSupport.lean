module

public import Erdos699.Eight025Rich
public import Erdos699.Eight025Paid

/-!
# Three labels of a row that cannot be covered by two

After setting aside two possible labels there are at most six others.
If all six gcds are at most 2^150, their product, including the small
factor 420, fits the budget in Paid. Thus any row with at most three
large primes that exceeds this budget has three distinct large labels,
and they exhaust the large-prime support.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Cubic025
open Finset ShortSpan Conic025

set_option Elab.async false
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 2000

private def labels (n j t : ℕ) : Finset ℕ :=
  (largeRow n t).image fun p ↦ j % p

private theorem third {n j t : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) (ht : t ∈ ({3,4,6,7} : Finset ℕ))
    (hn : ¬Paid n j t) (a b : ℕ) (hab : a < b) (hb : b ≤ t) :
    ∃ s : ℕ, s ∈ labels n j t ∧ s ≤ t ∧ s ≠ a ∧ s ≠ b ∧ 2^150 < Nat.gcd (n-t) (j-s) := by
  have ht8 : t < 8 := by simp at ht; omega
  let g := fun s ↦ Nat.gcd (n-t) (j-s)
  let R := ((range (t+1)).erase a).erase b
  let S := R.filter (fun s ↦ s ∈ labels n j t)
  have hcard : S.card ≤ 6 := by
    have ha' : a ∈ range (t+1) := mem_range.mpr (by omega)
    have hb' : b ∈ (range (t+1)).erase a :=
      mem_erase.mpr ⟨hab.ne',mem_range.mpr (by omega)⟩
    apply (card_filter_le _ _).trans
    unfold R
    rw [card_erase_of_mem hb', card_erase_of_mem ha', card_range]
    omega
  by_contra! hall
  have hprod : (∏ s ∈ S, g s) ≤ (2^150)^6 := by
    have hu (s) (hs : s ∈ S) : g s ≤ 2^150 := by
      obtain ⟨hs,hs'⟩ := mem_filter.mp hs
      obtain ⟨hsb,hsa,hst⟩ := (show s ≠ b ∧ s ≠ a ∧ s < t+1 by
        simpa only [R,mem_erase,mem_range] using hs)
      exact hall s hs' (by omega) hsa hsb
    apply (prod_le_prod (fun s hs ↦ hu s hs)).trans
    rw [prod_const]
    exact Nat.pow_le_pow_right (by decide) hcard
  apply hn
  refine ⟨a,b,hab,hb,fun Z haZ hbZ ↦ ⟨420 * ∏ s ∈ S, g s, ?_, ?_, ?_⟩⟩
  · exact Nat.mul_pos (by decide) (prod_pos fun s _ ↦ Nat.gcd_pos_of_pos_left _ (by omega))
  · exact (Nat.mul_le_mul_left _ hprod).trans (by decide +kernel)
  · rw [Nat.mul_assoc]
    apply row_pay hij hj hbad ht8 (free hr ht)
    intro p hp s hs he
    by_cases hsa : s = a
    · rw [hsa]; exact dvd_mul_of_dvd_right haZ _
    by_cases hsb : s = b
    · rw [hsb]; exact dvd_mul_of_dvd_right hbZ _
    have hm : s ∈ S := mem_filter.mpr ⟨mem_erase.mpr ⟨hsb,mem_erase.mpr
      ⟨hsa,mem_range.mpr (by omega)⟩⟩, mem_image.mpr ⟨p,hp,he⟩⟩
    exact dvd_mul_of_dvd_left (dvd_prod_of_mem g hm) _

private theorem sorted {P : ℕ → Prop} {a b c : ℕ}
    (ha : P a) (hb : P b) (hc : P c) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ x y z, x < y ∧ y < z ∧ P x ∧ P y ∧ P z := by
  rcases lt_or_gt_of_ne hab with h|h
  · rcases lt_or_gt_of_ne hbc with h'|h'
    · exact ⟨a,b,c,h,h',ha,hb,hc⟩
    rcases lt_or_gt_of_ne hac with hh|hh
    · exact ⟨a,c,b,hh,h',ha,hc,hb⟩
    exact ⟨c,a,b,hh,h,hc,ha,hb⟩
  · rcases lt_or_gt_of_ne hac with h'|h'
    · exact ⟨b,a,c,h,h',hb,ha,hc⟩
    rcases lt_or_gt_of_ne hbc with hh|hh
    · exact ⟨b,c,a,hh,h',hb,hc,ha⟩
    exact ⟨c,b,a,hh,h,hc,hb,ha⟩

private def heavy (n j t s : ℕ) : Prop :=
  s ∈ labels n j t ∧ s ≤ t ∧ 2^150 < Nat.gcd (n-t) (j-s)

private theorem triple {n j t : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) (ht : t ∈ ({3,4,6,7} : Finset ℕ))
    (hn : ¬Paid n j t) :
    ∃ a b c, a < b ∧ b < c ∧ heavy n j t a ∧ heavy n j t b ∧ heavy n j t c := by
  have ht' : 1 ≤ t ∧ t < 8 := by simp at ht; omega
  let P := fun s ↦ s ∈ labels n j t ∧ s ≤ t ∧ 2^150 < Nat.gcd (n-t) (j-s)
  have aux (x y : ℕ) (hxy : x ≠ y) (hx : x ≤ t) (hy : y ≤ t) :
      ∃ z, P z ∧ x ≠ z ∧ y ≠ z := by
    rcases lt_or_gt_of_ne hxy with h|h
    · obtain ⟨z,hz,htz,hx',hy',hg⟩ := third hij hj hbad hr ht hn x y h hy
      exact ⟨_,⟨hz,htz,hg⟩,hx'.symm,hy'.symm⟩
    · obtain ⟨z,hz,htz,hy',hx',hg⟩ := third hij hj hbad hr ht hn y x h hx
      exact ⟨_,⟨hz,htz,hg⟩,hx'.symm,hy'.symm⟩
  obtain ⟨x,hx,hx0,_⟩ := aux 0 1 (by decide) (Nat.zero_le _) ht'.1
  obtain ⟨y,hy,_,hxy⟩ := aux 0 x hx0 (Nat.zero_le _) hx.2.1
  obtain ⟨z,hz,hxz,hyz⟩ := aux x y hxy hx.2.1 hy.2.1
  exact sorted hx hy hz hxy hxz hyz

theorem rich_of_not_paid {n j t : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) (ht : t ∈ ({3,4,6,7} : Finset ℕ))
    (hn : ¬Paid n j t) :
    ∃ A, Rich n j t A := by
  obtain ⟨a,b,c,hab,hbc,ha,hb,hc⟩ := triple hij hj hbad hr ht hn
  exact ⟨⟨a,b,c⟩, ⟨hab,hbc,hc.2.1⟩,ha.2.2,hb.2.2,hc.2.2⟩

theorem supported_of_three {n j t : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) (ht : t ∈ ({3,4,6,7} : Finset ℕ))
    (hn : ¬Paid n j t) (hcard : (largeRow n t).card ≤ 3) :
    ∃ A, Supported n j t A := by
  have ht' : 1 ≤ t ∧ t < 8 := by simp at ht; omega
  obtain ⟨a,b,c,hab,hbc,ha,hb,hc⟩ := triple hij hj hbad hr ht hn
  have heq : ({a,b,c} : Finset ℕ) = labels n j t := by
    apply eq_of_subset_of_card_le
    · exact insert_subset ha.1 (insert_subset hb.1 (singleton_subset_iff.mpr hc.1))
    · exact (card_image_le.trans hcard).trans (by simp [hab.ne,hbc.ne,(hab.trans hbc).ne])
  refine ⟨⟨a,b,c⟩, ⟨hab,hbc,hc.2.1⟩,ha.2.2,hb.2.2,hc.2.2, fun Z haZ hbZ hcZ ↦ ?_⟩
  apply row_pay hij hj hbad ht'.2 (free hr ht)
  intro p hp s _ hps
  have hs : s ∈ labels n j t := mem_image.mpr ⟨p,hp,hps⟩
  rw [← heq] at hs
  simp only [mem_insert,mem_singleton] at hs
  rcases hs with rfl|rfl|rfl
  · exact haZ
  · exact hbZ
  · exact hcZ

end Erdos699.Peaks.Eight.Cubic025
