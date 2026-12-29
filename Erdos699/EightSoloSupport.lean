module

public import Erdos699.EightSoloLoss
public import Erdos699.EightSoloCurveLine
public import Erdos699.Eight025SingleMark
import all Erdos699.Eight025CubicSupport

/-!
# Three labels accounting for a row up to a common small multiplier
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Solo
open Finset ShortSpan Conic025 Cubic025 Quartic025

set_option Elab.async false
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 1000000000

variable {n j t : ℕ}

def Covers (n j t : ℕ) (A : Tri) : Prop :=
  A.good t ∧ 2^150 < Nat.gcd (n-t) (j-A.a) ∧ 2^150 < Nat.gcd (n-t) (j-A.b) ∧
  2^150 < Nat.gcd (n-t) (j-A.c) ∧
  ∀ Z : ℕ, Nat.gcd (n-t) (j-A.a) ∣ Z → Nat.gcd (n-t) (j-A.b) ∣ Z →
    Nat.gcd (n-t) (j-A.c) ∣ Z → n-t ∣ 420*(loss n j*Z)

theorem cover_three (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) (ht : t ∈ ({3,4,6,7} : Finset ℕ))
    (hn : ¬Paid n j t) (hcard : (largeMarks n j t).card ≤ 3) :
    ∃ A, Covers n j t A := by
  have ht' : t < 8 := by simp at ht; omega
  obtain ⟨a,b,c,hab,hbc,ha,hb,hc⟩ := Cubic025.triple hij hj hbad hr ht hn
  have mem {s : ℕ} (hm : s ∈ marks n j t) (hg : 2^150 < Nat.gcd (n-t) (j-s)) :
      s ∈ largeMarks n j t := mem_filter.mpr ⟨hm,(by decide : 2^145 < 2^150).trans hg⟩
  have heq : ({a,b,c} : Finset ℕ) = largeMarks n j t := by
    apply eq_of_subset_of_card_le
    · exact insert_subset (mem ha.1 ha.2.2) (insert_subset (mem hb.1 hb.2.2)
        (singleton_subset_iff.mpr (mem hc.1 hc.2.2)))
    · exact hcard.trans (by simp [hab.ne,hbc.ne,(hab.trans hbc).ne])
  refine ⟨⟨a,b,c⟩, ⟨hab,hbc,hc.2.1⟩,ha.2.2,hb.2.2,hc.2.2, fun Z haZ hbZ hcZ ↦ ?_⟩
  apply row_pay hij hj hbad ht' (free hr ht)
  intro p hp s hs hps
  rcases le_or_gt (Nat.gcd (n-t) (j-s)) (2^145) with h|h
  · exact dvd_mul_of_dvd_left (small_dvd ht' hs h) _
  have hm : s ∈ largeMarks n j t := mem_filter.mpr ⟨mem_image.mpr ⟨p,hp,hps⟩,h⟩
  rw [← heq] at hm
  apply dvd_mul_of_dvd_right
  simp only [mem_insert,mem_singleton] at hm
  rcases hm with rfl|rfl|rfl
  · exact haZ
  · exact hbZ
  · exact hcZ

theorem big_label (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) (ht : t < 8) :
    ∃ s : ℕ, s ≤ t ∧ 2^12000 < Nat.gcd (n-t) (j-s) := by
  obtain ⟨s,_,hs,hg⟩ := visible_mark hij hj hbad hr ht
  exact ⟨s,hs,huge (by decide) (large hij hj hbad) hg⟩

theorem big_origin (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) : 2^12000 < Nat.gcd n j := by
  obtain ⟨s,hs,hg⟩ := big_label hij hj hbad hr (by decide : 0 < 8)
  simpa [Nat.eq_zero_of_le_zero hs] using hg

end Erdos699.Peaks.Eight.Solo
