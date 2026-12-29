module

public import Erdos699.EightSoloPrimeStrongDefs
public import Erdos699.EightSoloFour
import all Erdos699.Eight025QuarticForce
import all Erdos699.EightGridSupport
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Ring

/-!
# At least thirteen strong marks on the four free rows

If the four rows supplied at most twelve strong marks, a quartic
through those marks and the origin could omit its pure Y⁴ term.
The origin supplies more than twice the entire loss from weak marks.
Consequently the quartic vanishes at the candidate, contradicting
the previously proved existence of four large marks on one row.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Solo
open Finset ShortSpan Conic025 Quartic025

set_option Elab.async false
set_option maxHeartbeats 2300000
set_option exponentiation.threshold 1000000000

variable {n j t : ℕ}

theorem strong_row_pay (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) (ht : t ∈ ({3,4,6,7} : Finset ℕ))
    {Z : ℕ} (hz : ∀ s ∈ strongMarks n j t, Nat.gcd (n-t) (j-s) ∣ Z) :
    n-t ∣ 420*(strongLoss n j * Z) := by
  have ht' : t < 8 := by simp at ht; omega
  apply row_pay hij hj hbad ht' (free hr ht)
  intro p hp s hs he
  rcases le_or_gt ((Nat.gcd (n-t) (j-s))^1000000) (n^1997) with h|h
  · exact dvd_mul_of_dvd_left (weak_dvd ht' hs h) _
  exact dvd_mul_of_dvd_right (hz s (mem_filter.mpr ⟨mem_image.mpr ⟨p,hp,he⟩,h⟩)) _

theorem strong_quartic_zero (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) {Z : ℕ} (hu : Z ≤ 2^145*n^4)
    (hz : Nat.gcd n j ∣ Z)
    (hrows : ∀ t ∈ ({3,4,6,7} : Finset ℕ), n-t ∣ 420*(strongLoss n j * Z)) :
    Z = 0 := by
  by_contra hne
  have hn : 1 < n := by omega
  have hd := Nat.le_of_dvd (Nat.mul_pos (by decide : 0 < 420^11)
      (Nat.mul_pos (strongLoss_pos (by omega)) (Nat.pos_of_ne_zero hne)))
    (Quartic025.paid (by omega : 8 ≤ n) hrows (dvd_mul_of_dvd_right hz _))
  have h4 : n^4 ≤ 16*((n-6)*((n-7)*((n-3)*(n-4)))) := by
    rw [show n^4 = n*(n*(n*n)) by ring, show 16*((n-6)*((n-7)*((n-3)*(n-4)))) =
      2*(n-6)*(2*(n-7)*(2*(n-3)*(2*(n-4)))) by ring]
    exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega)))
  have he : Nat.gcd n j * n^4 ≤ (16*420^11*2^145*strongLoss n j)*n^4 := by
    calc
      _ ≤ Nat.gcd n j * (16*((n-6)*((n-7)*((n-3)*(n-4))))) := Nat.mul_le_mul_left _ h4
      _ = 16 * (Nat.gcd n j * ((n-6)*((n-7)*((n-3)*(n-4))))) := by ring
      _ ≤ 16 * (420^11 * (strongLoss n j * Z)) := Nat.mul_le_mul_left _ hd
      _ ≤ 16 * (420^11 * (strongLoss n j * (2^145*n^4))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hu))
      _ = _ := by rw [Nat.mul_left_comm (strongLoss n j)]; simp only [Nat.mul_assoc]
  have hg := Nat.le_of_mul_le_mul_right he (pow_pos (by omega : 0 < n) _)
  have hp := (Conic025.gcd_power hij hj hbad hr).trans (Nat.pow_le_pow_left hg 1000000)
  have hc : (16*420^11*2^145)^1000000 ≤ n^3 :=
    GridSupport.scale_bound (by decide : 0 < 2)
      (by decide +kernel : 16*420^11*2^145 ≤ 2^250) (large hij hj hbad) (by decide)
  rw [mul_pow] at hp
  have h := hp.trans (Nat.mul_le_mul hc (strongLoss_le (j:=j) hn.le))
  rw [← pow_add] at h
  exact (Nat.pow_lt_pow_right hn (by decide : 3+71892 < 166099)).not_ge h

theorem strong_free_total (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) :
    13 ≤ ∑ t ∈ ({3,4,6,7} : Finset ℕ), (strongMarks n j t).card := by
  by_contra! h
  let T : Finset ℕ := {3,4,6,7}
  let B := T.sigma (strongMarks n j)
  let S := insert ((0,0) : ℕ × ℕ) (B.image fun p => (p.1,p.2))
  have ht8 (t : ℕ) (ht : t ∈ T) : t < 8 := by simp [T] at ht; omega
  have hc : S.card ≤ 13 := by
    apply (card_insert_le ..).trans
    apply Nat.succ_le_succ
    apply card_image_le.trans
    rw [show B = T.sigma (strongMarks n j) by rfl,card_sigma]
    exact Nat.le_of_lt_succ h
  have hm (p : ℕ × ℕ) (hp : p ∈ S) : p.1 < 8 ∧ p.2 < 8 := by
    rcases mem_insert.mp hp with rfl|hp
    · exact ⟨by decide,by decide⟩
    obtain ⟨⟨t,s⟩,hB,rfl⟩ := mem_image.mp hp
    obtain ⟨ht,hs⟩ := mem_sigma.mp hB
    have ht' := ht8 t ht
    exact ⟨ht',(mark_le hij hj hbad ht' (mem_filter.mp hs).1).trans_lt ht'⟩
  obtain ⟨P,hk,hne,hz,hb,hl⟩ := Box.thirteen_vertical hc hm
  have hval (t s : ℕ) (ht : t < 8) (hs : s ≤ t) (hm : (t,s) ∈ S) :
      Nat.gcd (n-t) (j-s) ∣ (P.val n j).natAbs := by
    have hd := P.grid_dvd (by omega : t ≤ n) (by omega : s ≤ j)
    have hzero : P.val t s = 0 := hz (t,s) hm
    rw [hzero,sub_zero] at hd
    exact Int.natAbs_dvd_natAbs.mpr hd
  have hzero : P.val n j = 0 := by
    apply Int.natAbs_eq_zero.mp
    apply strong_quartic_zero hij hj hbad hr (hb n j (by omega) (by omega))
    · exact hval 0 0 (by decide) le_rfl (mem_insert_self ..)
    intro t ht
    apply strong_row_pay hij hj hbad hr ht
    intro s hs
    exact hval t s (ht8 t ht) (mark_le hij hj hbad (ht8 t ht) (mem_filter.mp hs).1)
      (mem_insert_of_mem (mem_image.mpr ⟨⟨t,s⟩,mem_sigma.mpr ⟨ht,hs⟩,rfl⟩))
  obtain ⟨t,ht,h4⟩ := four_large hij hj hbad hr
  exact (Nat.not_succ_le_self 3) (h4.trans (P.three_large hij hj hbad hr ht hne hk hl hzero))

theorem strong_four (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) :
    ∃ t ∈ ({3,4,6,7} : Finset ℕ), 4 ≤ (strongMarks n j t).card := by
  by_contra! h
  have hu := (strong_free_total hij hj hbad hr).trans
    (sum_le_sum fun t ht => Nat.le_of_lt_succ (h t ht))
  exact (by decide +kernel : ¬13 ≤ ∑ _t ∈ ({3,4,6,7} : Finset ℕ), 3) hu

end Erdos699.Peaks.Eight.Solo
