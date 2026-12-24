module

public import Erdos699.SevenSquare

/-! Two instances of the estimate using the difference of the endpoint squares. -/

@[expose] public section
namespace Erdos699.Seven.Square

set_option exponentiation.threshold 7000000
set_option maxHeartbeats 30000000

def rowA : Row :=
  ⟨⟨133, 1721, 1⟩, ⟨19, 780, 1⟩, ⟨66, 1983, 1⟩, 11, 11, 8, 346, 306,
   57468145721077213379222362235863110944700,
   449960242022034801178139241314943636877382054258543093728144790091860,
   8285278292468610192709469840, 5652, 23, [15, 4], [11, 8]⟩

theorem rowA_ok : rowA.ok := by decide +kernel

def rowB : Row :=
  ⟨⟨329, 1732, 2⟩, ⟨47, 785, 1⟩, ⟨162, 1980, 2⟩, 27, 27, 20, 347, 303,
   19499771246791071192340957552492607935516086445826135504782911841522535732952919712977935665860637796,
   26037184447682421980371002739444896139608844398269749276766905536237601072208881080009908650976210135131709615089274236599094439472320352229910721246582222772326098773641,
   426964488652844271628003987401463951112299340152053484922618616997471, 2299, 2235, [37, 10], [27, 20]⟩

theorem rowB_ok : rowB.ok := by decide +kernel

end Erdos699.Seven.Square

namespace Erdos699.Seven
open Peaks Peaks.Slots

theorem square012a {n : ℕ} (hn : 2^524288 ≤ n)
    (h2 : top n 7 2 ∣ n) (h3 : top n 7 3 ∣ n-1) (h5 : top n 7 5 ∣ n-2) :
    Ten.level n 7 2 ≤ 1722 ∨ Ten.level n 7 3 ≤ 781 ∨ Ten.level n 7 5 ≤ 1984 :=
  Square.rowA.bound hn h2 h3 h5 Square.rowA_ok

theorem square012b {n : ℕ} (hn : 2^524288 ≤ n)
    (h2 : top n 7 2 ∣ n) (h3 : top n 7 3 ∣ n-1) (h5 : top n 7 5 ∣ n-2) :
    Ten.level n 7 2 ≤ 1734 ∨ Ten.level n 7 3 ≤ 786 ∨ Ten.level n 7 5 ≤ 1982 :=
  Square.rowB.bound hn h2 h3 h5 Square.rowB_ok

end Erdos699.Seven
