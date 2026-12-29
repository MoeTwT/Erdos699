module

public import Erdos699.EightSoloTest
public import Erdos699.EightSoloPrimeSplit
import Erdos699.Eight025AxisLimit

/-!
# Necessary arithmetic conditions on the four lists of roots

The number of different roots equals the strong support size. If there are
at most eighteen strong marks overall, the four lists carry thirteen or fourteen.
The origin is another zero, so neither boundary line can meet all four lists.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Solo
open Finset ShortSpan Quartic025

set_option Elab.async false
set_option maxHeartbeats 1800000

variable {n j t : ℕ} {P : Poly} {R A B C D : Roots}

theorem row_count (hw : RowWitness P n j t R) :
    R.count = (strongMarks n j t).card := by
  obtain ⟨hab,hbc,hcd,_,he,_⟩ := hw
  rw [← he]
  simp only [Roots.count,Roots.labels,card_insert_eq_ite,mem_insert,mem_singleton,card_singleton]
  split_ifs <;> omega

theorem row_distinct (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) (ht : t ∈ ({3,4,6,7} : Finset ℕ))
    (hw : RowWitness P n j t R) : R.a < R.d := by
  have h2 := strong_two hij hj hbad hr ht
  rw [← row_count hw] at h2
  obtain ⟨hab,hbc,hcd,_⟩ := hw
  by_contra! h
  simp [Roots.count,show R.a = R.b by omega,show R.b = R.c by omega,
    show R.c = R.d by omega] at h2

theorem count_bounds (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) (he : strongCount n j ≤ 18)
    (ha : RowWitness P n j 3 A) (hb : RowWitness P n j 4 B)
    (hc6 : RowWitness P n j 6 C) (hd : RowWitness P n j 7 D) :
    13 ≤ A.count+B.count+C.count+D.count ∧ A.count+B.count+C.count+D.count ≤ 14 := by
  rw [row_count ha,row_count hb,row_count hc6,row_count hd]
  have hl := strong_free_total hij hj hbad hr
  have hu := strong_free_le hij hj hbad hr he
  simp [sum_insert] at hl hu
  omega

theorem axes_clear (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) (hc : SmallCurve P n j)
    (ha : RowWitness P n j 3 A) (hb : RowWitness P n j 4 B)
    (hc6 : RowWitness P n j 6 C) (hd : RowWitness P n j 7 D) :
    (¬(A.a = 0 ∧ B.a = 0 ∧ C.a = 0 ∧ D.a = 0)) ∧
    (¬(A.d = 3 ∧ B.d = 4 ∧ C.d = 6 ∧ D.d = 7)) := by
  have zero {u v : ℕ} (hu : u < 8) (hv : v ∈ strongMarks n j u) :
      P.val u v = 0 :=
    hc.2.2.2 u hu v (strong_to_large hij hj hbad u hv)
  have ho : P.val 0 0 = 0 := by
    obtain ⟨s,hs⟩ := card_pos.mp (strong_one hij hj hbad hr (by decide : 0 < 8))
    have he := Nat.eq_zero_of_le_zero (mark_le hij hj hbad (by decide) (mem_filter.mp hs).1)
    subst s
    exact zero (by decide : 0 < 8) hs
  have vanish {u : ℕ} {T : Roots} (hu : u < 8) (hw : RowWitness P n j u T) :
      P.val u T.a = 0 ∧ P.val u T.d = 0 := by
    constructor <;> apply zero hu <;> rw [← hw.2.2.2.2.1] <;> simp [Roots.labels]
  have h3 := vanish (by decide : 3 < 8) ha
  have h4 := vanish (by decide : 4 < 8) hb
  have h6 := vanish (by decide : 6 < 8) hc6
  have h7 := vanish (by decide : 7 < 8) hd
  have avoid (c : ℤ) (hl : (j:ℤ) ≠ c*n+0)
      (z3 : P.val 3 (c*3) = 0) (z4 : P.val 4 (c*4) = 0)
      (z6 : P.val 6 (c*6) = 0) (z7 : P.val 7 (c*7) = 0) : False := by
    apply (by decide : ¬({0,3,4,6,7} : Finset ℕ).card ≤ 4)
    apply P.line_limit hij hj hbad hr hc.1
      (fun t ht => hc.2.1 t (by omega)) hc.2.2.1 hl
    intro u hu
    simp only [mem_insert,mem_singleton] at hu
    rcases hu with rfl|rfl|rfl|rfl|rfl
    · simpa using ho
    · simpa using z3
    · simpa using z4
    · simpa using z6
    · simpa using z7
  constructor
  · rintro ⟨e3,e4,e6,e7⟩
    exact avoid 0 (by simp; omega) (by simpa [e3] using h3.1)
      (by simpa [e4] using h4.1) (by simpa [e6] using h6.1) (by simpa [e7] using h7.1)
  rintro ⟨e3,e4,e6,e7⟩
  exact avoid 1 (by simp; omega) (by simpa [e3] using h3.2)
    (by simpa [e4] using h4.2) (by simpa [e6] using h6.2) (by simpa [e7] using h7.2)

end Erdos699.Peaks.Eight.Solo
