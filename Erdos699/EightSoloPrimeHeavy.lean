module

public import Erdos699.EightSoloCurveLine
public import Erdos699.Eight025MarkProduct
public import Erdos699.Eight025Height

/-!
# A large gcd on every sparsely supported free row

Charge only the eight possible labels on this row for omitted small
gcds. Their product costs at most 1160 bits. Including the factor 840
still costs less than three units on the millionth-power scale.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Solo
open Finset ShortSpan Conic025 Quartic025

set_option Elab.async false
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 1000000000

variable {n j t : ℕ}

private theorem scale {a n d h u : ℕ} (ha : 1 < a) (hn : a^h ≤ n)
    (hd : d ≤ a^u) (hc : u*1000000 < h*3) : d^1000000 < n^3 := by
  apply (Nat.pow_le_pow_left hd _).trans_lt
  apply lt_of_lt_of_le _ (Nat.pow_le_pow_left hn 3)
  rw [← pow_mul, ← pow_mul]
  exact Nat.pow_lt_pow_right ha hc

theorem heavy_product (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) (ht : t ∈ ({3,4,6,7} : Finset ℕ)) :
    n^999997 < (∏ s ∈ largeMarks n j t, Nat.gcd (n-t) (j-s))^1000000 := by
  have ht' : t < 8 := by simp at ht; omega
  let g := fun s => Nat.gcd (n-t) (j-s)
  let M := ∏ s ∈ range 8, min (g s) (2^145)
  let P := ∏ s ∈ largeMarks n j t, g s
  have hpos (s : ℕ) : 0 < g s := Nat.gcd_pos_of_pos_left _ (by omega)
  have hm : 0 < M := prod_pos fun s _ => lt_min (hpos s) (by decide)
  have hp : 0 < P := prod_pos fun s _ => hpos s
  have hd : n-t ∣ 420 * (M * P) := by
    apply row_pay hij hj hbad ht' (free hr ht)
    intro p hpr s hs he
    change g s ∣ M * P
    rcases le_or_gt (g s) (2^145) with h|h
    · apply dvd_mul_of_dvd_left
      have hdiv := dvd_prod_of_mem (fun u => min (g u) (2^145))
        (mem_range.mpr (hs.trans_lt ht'))
      rwa [min_eq_left h] at hdiv
    have hs' : s ∈ largeMarks n j t :=
      mem_filter.mpr ⟨mem_image.mpr ⟨p,hpr,he⟩,h⟩
    exact dvd_mul_of_dvd_right (dvd_prod_of_mem g hs') _
  have hu : 840*M ≤ 2^1170 := by
    have hl : M ≤ ∏ _s ∈ range 8, (2:ℕ)^145 := prod_le_prod fun _ _ => min_le_right _ _
    rw [prod_const,card_range,← pow_mul] at hl
    exact (Nat.mul_le_mul_left _ hl).trans (by decide +kernel)
  have hh : CyclicEight.highPlacement (residues n 3) := by
    rcases hr with h|h|h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    exact Or.inr (Or.inr (Or.inl h))
  have hc := scale (by decide) (CyclicEight.high_height hij hj hbad hh) hu (by decide)
  have hle : n ≤ 840*M*P := by
    have ha := Nat.le_of_dvd (Nat.mul_pos (by decide) (Nat.mul_pos hm hp)) hd
    rw [Nat.mul_assoc]
    omega
  apply Nat.lt_of_mul_lt_mul_left (a:=n^3)
  rw [← pow_add]
  apply (Nat.pow_le_pow_left hle 1000000).trans_lt
  rw [mul_pow]
  exact Nat.mul_lt_mul_of_pos_right hc (pow_pos hp _)

theorem heavy_point_of_capacity {m E : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) (ht : t ∈ ({3,4,6,7} : Finset ℕ))
    (hcard : (largeMarks n j t).card ≤ m) (he : E*m ≤ 999997) :
    ∃ s ∈ marks n j t, s ≤ t ∧ 2^145 < Nat.gcd (n-t) (j-s) ∧
      n^E ≤ (Nat.gcd (n-t) (j-s))^1000000 := by
  have ht' : t < 8 := by simp at ht; omega
  by_contra! h
  apply (heavy_product hij hj hbad hr ht).not_ge
  rw [← prod_pow]
  have hsmall (s : ℕ) (hs : s ∈ largeMarks n j t) :
      (Nat.gcd (n-t) (j-s))^1000000 ≤ n^E := by
    obtain ⟨hs,hg⟩ := mem_filter.mp hs
    exact (h s hs (mark_le hij hj hbad ht' hs) hg).le
  apply (prod_le_prod hsmall).trans
  rw [prod_const,← pow_mul]
  exact Nat.pow_le_pow_right (by omega) ((Nat.mul_le_mul_left _ hcard).trans he)

theorem heavy_point (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) (ht : t ∈ ({3,4,6,7} : Finset ℕ))
    (hcard : (largeMarks n j t).card ≤ 3) :
    ∃ s ∈ marks n j t, s ≤ t ∧ 2^145 < Nat.gcd (n-t) (j-s) ∧
      n^307708 ≤ (Nat.gcd (n-t) (j-s))^1000000 :=
  heavy_point_of_capacity hij hj hbad hr ht hcard (by decide)

theorem heavy_point_three (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) (ht : t ∈ ({3,4,6,7} : Finset ℕ))
    (hcard : (largeMarks n j t).card ≤ 3) :
    ∃ s ∈ marks n j t, s ≤ t ∧ 2^145 < Nat.gcd (n-t) (j-s) ∧
      n^333332 ≤ (Nat.gcd (n-t) (j-s))^1000000 :=
  heavy_point_of_capacity hij hj hbad hr ht hcard (by decide)

theorem heavy_point_two (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) (ht : t ∈ ({3,4,6,7} : Finset ℕ))
    (hcard : (largeMarks n j t).card ≤ 2) :
    ∃ s ∈ marks n j t, s ≤ t ∧ 2^145 < Nat.gcd (n-t) (j-s) ∧
      n^499998 ≤ (Nat.gcd (n-t) (j-s))^1000000 :=
  heavy_point_of_capacity hij hj hbad hr ht hcard (by decide)

theorem heavy_point_one (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) (ht : t ∈ ({3,4,6,7} : Finset ℕ))
    (hcard : (largeMarks n j t).card ≤ 1) :
    ∃ s ∈ marks n j t, s ≤ t ∧ 2^145 < Nat.gcd (n-t) (j-s) ∧
      n^999997 ≤ (Nat.gcd (n-t) (j-s))^1000000 :=
  heavy_point_of_capacity hij hj hbad hr ht hcard (by decide)

end Erdos699.Peaks.Eight.Solo
