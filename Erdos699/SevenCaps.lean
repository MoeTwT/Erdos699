module

public import Erdos699.TenGraph

/-! Pairwise bounds on the three small prime powers for column seven. -/

@[expose] public section
namespace Erdos699.Seven
open Peaks Peaks.Slots Peaks.Ten

set_option exponentiation.threshold 1000000

theorem cap0 {n : ℕ} (hn : 2^524288 ≤ n) :
    Peaks.Ten.level n 7 3 ≤ 1829 ∨ Peaks.Ten.level n 7 2 ≤ 1731 :=
  (selected (by decide : 7 ≤ 34) hn).1

theorem cap1 {n : ℕ} (hn : 2^524288 ≤ n) :
    Peaks.Ten.level n 7 3 ≤ 1710 ∨ Peaks.Ten.level n 7 2 ≤ 2286 :=
  (selected (by decide : 7 ≤ 34) hn).2.1

theorem cap2 {n : ℕ} (hn : 2^524288 ≤ n) :
    Peaks.Ten.level n 7 2 ≤ 1789 ∨ Peaks.Ten.level n 7 5 ≤ 1780 :=
  (selected (by decide : 7 ≤ 34) hn).2.2.1

theorem cap3 {n : ℕ} (hn : 2^524288 ≤ n) :
    Peaks.Ten.level n 7 2 ≤ 2011 ∨ Peaks.Ten.level n 7 5 ≤ 1725 :=
  (selected (by decide : 7 ≤ 34) hn).2.2.2.1

theorem cap6 {n : ℕ} (hn : 2^524288 ≤ n) :
    Peaks.Ten.level n 7 2 ≤ 2189 ∨ Peaks.Ten.level n 7 5 ≤ 1534 :=
  (selected (by decide : 7 ≤ 34) hn).2.2.2.2.1

theorem cap19 {n : ℕ} (hn : 2^524288 ≤ n) :
    Peaks.Ten.level n 7 5 ≤ 2074 ∨ Peaks.Ten.level n 7 3 ≤ 1508 :=
  (selected (by decide : 7 ≤ 34) hn).2.2.2.2.2.1

theorem cap20 {n : ℕ} (hn : 2^524288 ≤ n) :
    Peaks.Ten.level n 7 5 ≤ 1873 ∨ Peaks.Ten.level n 7 3 ≤ 1678 :=
  (selected (by decide : 7 ≤ 34) hn).2.2.2.2.2.2.1

theorem cap21 {n : ℕ} (hn : 2^524288 ≤ n) :
    Peaks.Ten.level n 7 5 ≤ 1418 ∨ Peaks.Ten.level n 7 3 ≤ 2011 :=
  (selected (by decide : 7 ≤ 34) hn).2.2.2.2.2.2.2

end Erdos699.Seven
