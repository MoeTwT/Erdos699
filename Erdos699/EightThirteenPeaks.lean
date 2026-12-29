module

public import Erdos699.EightThirteenCaps
public import Erdos699.EightMoreSingle
public import Erdos699.EightPeakTable

/-! # Seven pair inequalities for the occupied rows of placement 5102 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.TwentyThree
open Finset Slots Nine Nine.Combine Solo ShortSpan ProductTree Residual

set_option Elab.async false
set_option exponentiation.threshold 1000000000
set_option maxHeartbeats 2700000
set_option maxRecDepth 15000

structure PeakData (x : Quad) : Prop where
  a : min x.a 747613 + min x.c 743222 < 1490835
  b : min x.b 706896 + min x.c 714196 < 1420610
  c : min x.c 699137 + min x.d 734441 < 1432670
  d : min x.a 770000 + min x.b 706233 < 1476233
  e : min x.b 715344 + min x.c 704511 < 1418856
  f : min x.c 736338 + min x.d 704804 < 1439834
  g : min x.a 750184 + min x.d 702011 < 1426911

variable {n j : ℕ}
variable (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩)
include hij hj hbad hr

theorem peak_data : PeakData (levels n) := by
  have ht := slot_lt n
  have hd := slot_dvd n
  have hs : (Quad.pack (slot n)).LE ⟨7,7,7,7⟩ :=
    ⟨Nat.le_of_lt_succ (ht 2),Nat.le_of_lt_succ (ht 3),
      Nat.le_of_lt_succ (ht 5),Nat.le_of_lt_succ (ht 7)⟩
  have hin := JointSlots.input hij hj hbad hs (hd 2) (hd 3) (hd 5) (hd 7)
  have hn := PeakBoundary.triple_large hij hj hbad (Or.inr (Or.inl hr))
  have hv := PeakBoundary.full_valid hin hn
  constructor
  · have h := hv ⟨⟨1,0,1,0⟩,⟨747613,0,743222,0⟩,1490835⟩
      (List.mem_iff_getElem.mpr ⟨713,by decide +kernel,by rfl⟩)
    simpa [Row.holds,Row.value] using h
  · have h := hv ⟨⟨0,1,1,0⟩,⟨0,706896,714196,0⟩,1420610⟩
      (List.mem_iff_getElem.mpr ⟨55,by decide +kernel,by rfl⟩)
    simpa [Row.holds,Row.value] using h
  · have h := hv ⟨⟨0,0,1,1⟩,⟨0,0,699137,734441⟩,1432670⟩
      (List.mem_iff_getElem.mpr ⟨109,by decide +kernel,by rfl⟩)
    simpa [Row.holds,Row.value] using h
  · have h := hv ⟨⟨1,1,0,0⟩,⟨770000,706233,0,0⟩,1476233⟩
      (List.mem_iff_getElem.mpr ⟨268,by decide +kernel,by rfl⟩)
    simpa [Row.holds,Row.value] using h
  · have h := hv ⟨⟨0,1,1,0⟩,⟨0,715344,704511,0⟩,1418856⟩
      (List.mem_iff_getElem.mpr ⟨708,by decide +kernel,by rfl⟩)
    simpa [Row.holds,Row.value] using h
  · have h := hv ⟨⟨0,0,1,1⟩,⟨0,0,736338,704804⟩,1439834⟩
      (List.mem_iff_getElem.mpr ⟨636,by decide +kernel,by rfl⟩)
    simpa [Row.holds,Row.value] using h
  · have h := hv ⟨⟨1,0,0,1⟩,⟨750184,0,0,702011⟩,1426911⟩
      (List.mem_iff_getElem.mpr ⟨58,by decide +kernel,by rfl⟩)
    simpa [Row.holds,Row.value] using h

theorem singleton_level {p t : ℕ} (hp : p ∈ Erdos699.Peaks.indices 8)
    (hslot : slot n p = t) (hc : (rowPoints n j t).card = 1) :
    1000000 ≤ low 9 1000000 n p + 3 + 1997*t + (∑ q ∈ rowPoints n j t, score n j q) := by
  rw [rowPoints_card] at hc
  obtain ⟨s,hs⟩ := card_eq_one.mp hc
  rw [rowPoints_sum,hs,sum_singleton]
  by_contra! h
  exact no_single_cap (e:=score n j (t,s)+1) hij hj hbad (Or.inr (Or.inl hr)) hp hslot
    (by omega) ⟨s,hs,Nat.lt_pow_succ_log_self (by omega : 1 < n) _⟩

end Erdos699.Peaks.Eight.Quint.TwentyThree
