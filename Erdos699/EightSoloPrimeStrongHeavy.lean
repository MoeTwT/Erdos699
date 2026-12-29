module

public import Erdos699.EightSoloPrimeStrong
public import Erdos699.EightTwistGrid
import all Erdos699.EightSoloLoss

/-!
# Mass of the strong marks on a free row

At most eight omitted labels each cost 1997 units. For a sparse row
we can account for the number of strong labels before rounding, so
three strong marks suffice to produce a point of weight over 330004.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Solo
open Finset ShortSpan Conic025 Quartic025

set_option Elab.async false
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 1000000000

variable {n j t : ℕ}

theorem strong_to_large (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j)) (t : ℕ) :
    strongMarks n j t ⊆ largeMarks n j t := by
  intro s hs
  obtain ⟨hm,hg⟩ := mem_filter.mp hs
  exact mem_filter.mpr ⟨hm,transfer (by decide : 1 < 2) (large hij hj hbad) hg
    (by decide) (by decide : 145*1000000 ≤ 100000000*1997)⟩

private theorem small {a c n : ℕ} (ha : 1 < a) (hc : c ≤ a^10) (hn : a^100000000 ≤ n) :
    c^1000000 < n := by
  apply (Nat.pow_le_pow_left hc _).trans_lt
  rw [← pow_mul]
  exact (Nat.pow_lt_pow_right ha (by decide : 10*1000000 < 100000000)).trans_le hn

theorem strong_product_precise (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) (ht : t ∈ ({3,4,6,7} : Finset ℕ)) :
    n^(984023 + 1997*(strongMarks n j t).card) <
      (∏ s ∈ strongMarks n j t, Nat.gcd (n-t) (j-s))^1000000 := by
  have ht' : t < 8 := by simp at ht; omega
  let g := fun s => Nat.gcd (n-t) (j-s)
  let S := strongMarks n j t
  let W := (marks n j t).filter fun s => ¬n^1997 < (g s)^1000000
  have hc : S.card + W.card ≤ 8 := by
    have hs : marks n j t ⊆ range 8 := fun _ hm =>
      mem_range.mpr ((mark_le hij hj hbad ht' hm).trans_lt ht')
    apply le_trans _ ((card_le_card hs).trans (card_range 8).le)
    exact (card_filter_add_card_filter_not (s:=marks n j t)
      (fun s => n^1997 < (g s)^1000000)).le
  let P := ∏ s ∈ marks n j t, g s
  have hp : 0 < P := prod_pos fun _ _ => Nat.gcd_pos_of_pos_left _ (by omega)
  have hd : n-t ∣ 420*P := by
    apply row_pay hij hj hbad ht' (free hr ht)
    intro p hp s _ he
    exact dvd_prod_of_mem g (show s ∈ marks n j t from mem_image.mpr ⟨p,hp,he⟩)
  have ha : n ≤ 840*P := by
    have := Nat.le_of_dvd (Nat.mul_pos (by decide) hp) hd
    omega
  have hP : n^999999 < P^1000000 := by
    apply Nat.lt_of_mul_lt_mul_left (a:=n)
    rw [← pow_succ']
    apply (Nat.pow_le_pow_left ha 1000000).trans_lt
    rw [mul_pow]
    exact Nat.mul_lt_mul_of_pos_right
      (small (by decide) (by decide : 840 ≤ 2^10) (large hij hj hbad)) (pow_pos hp _)
  have hw : (∏ s ∈ W, g s)^1000000 ≤ n^(1997*W.card) := by
    rw [← prod_pow,pow_mul,← prod_const]
    apply prod_le_prod
    intro s hs
    exact le_of_not_gt (mem_filter.mp hs).2
  have he : P = (∏ s ∈ S, g s) * (∏ s ∈ W, g s) :=
    (prod_filter_mul_prod_filter_not (marks n j t) (fun s => n^1997 < (g s)^1000000) g).symm
  rw [he,mul_pow] at hP
  apply Nat.lt_of_mul_lt_mul_right (a:=n^(1997*W.card))
  rw [← pow_add]
  apply (Nat.pow_le_pow_right (by omega : 0 < n)
    (show 984023+1997*S.card + 1997*W.card ≤ 999999 by omega)).trans_lt
  exact hP.trans_le (Nat.mul_le_mul_left _ hw)

theorem strong_product (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) (ht : t ∈ ({3,4,6,7} : Finset ℕ)) :
    n^984023 < (∏ s ∈ strongMarks n j t, Nat.gcd (n-t) (j-s))^1000000 :=
  (Nat.pow_le_pow_right (by omega : 0 < n) (Nat.le_add_right _ _)).trans_lt
    (strong_product_precise hij hj hbad hr ht)

theorem strong_heavy {m E : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) (ht : t ∈ ({3,4,6,7} : Finset ℕ))
    (hcard : (strongMarks n j t).card ≤ m) (he : (E-1997)*m ≤ 984023) :
    ∃ s ∈ strongMarks n j t, s ≤ t ∧ 2^145 < Nat.gcd (n-t) (j-s) ∧
      n^E ≤ (Nat.gcd (n-t) (j-s))^1000000 := by
  have ht' : t < 8 := by simp at ht; omega
  by_contra! h
  apply (strong_product_precise hij hj hbad hr ht).not_ge
  rw [← prod_pow]
  have hsmall (s : ℕ) (hs : s ∈ strongMarks n j t) :
      (Nat.gcd (n-t) (j-s))^1000000 ≤ n^E := by
    obtain ⟨hm,hg⟩ := mem_filter.mp (strong_to_large hij hj hbad t hs)
    exact (h s hs (mark_le hij hj hbad ht' hm) hg).le
  apply (prod_le_prod hsmall).trans
  rw [prod_const,← pow_mul]
  apply Nat.pow_le_pow_right (by omega : 0 < n)
  have hx := (Nat.mul_le_mul_left _ hcard).trans he
  rw [Nat.sub_mul] at hx
  omega

theorem strong_two (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) (ht : t ∈ ({3,4,6,7} : Finset ℕ)) :
    2 ≤ (strongMarks n j t).card := by
  by_contra! h
  obtain ⟨s,_,hs,_,hg⟩ := strong_heavy (E:=769800) hij hj hbad hr ht
    (Nat.le_of_lt_succ h) (by decide)
  exact hg.not_gt (slot_gcd_lt hij hj hbad (by simp at ht; omega) hs)

theorem strong_heavy_three (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) (ht : t ∈ ({3,4,6,7} : Finset ℕ))
    (hcard : (strongMarks n j t).card ≤ 3) :
    ∃ s ∈ strongMarks n j t, s ≤ t ∧ 2^145 < Nat.gcd (n-t) (j-s) ∧
      n^328007 ≤ (Nat.gcd (n-t) (j-s))^1000000 :=
  strong_heavy hij hj hbad hr ht hcard (by decide)

end Erdos699.Peaks.Eight.Solo
