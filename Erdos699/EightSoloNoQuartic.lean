module

public import Erdos699.EightSoloVerified
public import Erdos699.EightSoloCurveSearch
public import Erdos699.EightSoloGridEscapeLine

/-!
# A single candidate in the three placements admits no small quartic

No bound on the candidate or on its number of marks is assumed. The
finite check concerns four sorted lists of labels between 0 and 7.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Solo
open Finset ShortSpan Quartic025 LineCover

set_option Elab.async false
set_option maxHeartbeats 2000000

variable {n j : ℕ}

theorem no_small_curve (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) (P : Poly) : ¬SmallCurve P n j := by
  intro hc
  obtain ⟨A,ha⟩ := strong_row_witness P hij hj hbad hr hc (by decide : 3 ∈ ({3,4,6,7} : Finset ℕ))
  obtain ⟨B,hb⟩ := strong_row_witness P hij hj hbad hr hc (by decide : 4 ∈ ({3,4,6,7} : Finset ℕ))
  obtain ⟨C,hc6⟩ := strong_row_witness P hij hj hbad hr hc (by decide : 6 ∈ ({3,4,6,7} : Finset ℕ))
  obtain ⟨D,hd⟩ := strong_row_witness P hij hj hbad hr hc (by decide : 7 ∈ ({3,4,6,7} : Finset ℕ))
  have order {t : ℕ} {R : Roots} (ht : t ∈ ({3,4,6,7} : Finset ℕ))
      (hw : RowWitness P n j t R) : Search.sorted t R :=
    ⟨hw.1,hw.2.1,hw.2.2.1,hw.2.2.2.1,row_distinct hij hj hbad hr ht hw⟩
  have fa := section_of_row hij hj hbad hr hc (by decide) ha
  have fb := section_of_row hij hj hbad hr hc (by decide) hb
  have fc := section_of_row hij hj hbad hr hc (by decide) hc6
  have fd := section_of_row hij hj hbad hr hc (by decide) hd
  have hlo : 13 ≤ A.count+B.count+C.count+D.count := by
    rw [row_count ha,row_count hb,row_count hc6,row_count hd]
    have hl := strong_free_total hij hj hbad hr
    simp [sum_insert] at hl
    omega
  obtain ⟨h6,h7,hp⟩ := root_moments hc.1 fa fb fc fd
  have hno := Search.impossible (order (by decide) ha) (order (by decide) hb)
    (order (by decide) hc6) (order (by decide) hd) hlo h6 h7 hp
  have hyes := curve_passes hij hj hbad hr hc ha hb hc6 hd fa fb fc fd
  rw [hyes] at hno
  contradiction

theorem nineteen_strong (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) : 19 ≤ strongCount n j :=
  nineteen_of_no_curve hij hj hbad hr (no_small_curve hij hj hbad hr)

theorem fourteen_free (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) :
    14 ≤ ∑ t ∈ ({3,4,6,7} : Finset ℕ), (strongMarks n j t).card :=
  fourteen_free_of_no_curve hij hj hbad hr (no_small_curve hij hj hbad hr)

theorem fifteen_off_line (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) {l : Line} (hl : valid l) :
    15 ≤ ∑ t ∈ range 8, ((strongMarks n j t).filter fun s => ¬hit t s l).card :=
  fifteen_off_line_of_no_curve hij hj hbad hr (no_small_curve hij hj hbad hr) hl

end Erdos699.Peaks.Eight.Solo
