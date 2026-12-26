module

public import Erdos699.SevenLargeCRT
public import Erdos699.SevenCRTPower
public import Erdos699.SevenCRT550
public import Erdos699.SevenCRT900

/-!
# Two CRT intervals for the peak order (0, 2, 1)

Only the initial peak bounds and the previously established binary floor
enter this argument. No joint Padé estimate for this order is required.
-/

@[expose] public section
namespace Erdos699.Seven
open Peaks Peaks.Slots

set_option exponentiation.threshold 3000000

namespace LargeCRT

theorem Rise021.lower {n a b : ℕ} (hc : Rise021 a b) (h : Bad n) (hs : AtSlots n 0 2 1)
    (ha : 2^a ≤ n) (ha2 : 2 ≤ a) : 2^b ≤ n := by
  obtain ⟨hl₂,hl₃,_,_,_,heven,_⟩ := limits h
  apply hc.from_clogs (d₂:=depth n 7 2) (d₃:=depth n 7 3) (d₅:=depth n 7 5)
    ha ha2 hs.1 hs.2.1 hs.2.2 hl₂ hl₃
  intro hn
  exact ⟨(heven hn).1, (heven hn).2.1⟩

end LargeCRT

theorem floor021_550 {n : ℕ} (h : Bad n) (hs : AtSlots n 0 2 1) : 2^550000000 ≤ n :=
  LargeCRT.rise550.lower h hs (floor_large h) (by decide)

theorem floor021 {n : ℕ} (h : Bad n) (hs : AtSlots n 0 2 1) : 2^900000000 ≤ n :=
  LargeCRT.rise900.lower h hs (floor021_550 h hs) (by decide)

end Erdos699.Seven
