module

public import Erdos699.SevenDynamicAP

/-!
# A joint estimate with the middle factor divisible by the power of five

The two sides contribute the powers of two and three. The numerical
block at two lies strictly between consecutive powers of two.
-/

@[expose] public section
namespace Erdos699.Seven.DynamicAP
open Peaks Peaks.Slots

set_option exponentiation.threshold 7000000
set_option maxHeartbeats 30000000

def atFive : Row :=
  ⟨⟨5,2,25^55,1757,2⟩, ⟨2,3,31472*10^38,1937,2⟩, ⟨3,1,3^55,1196,1⟩,
   18,37,37,125,50,569942*10^39,117368*10^145,21071*10^101,2996,28394⟩

theorem atFive_ok : atFive.ok := by decide +kernel

theorem middle_five {n : ℕ} (hn : 2^524288 ≤ n) (hm : top n 7 5 ∣ n-1)
    (hs : top n 7 2 * top n 7 3 ∣ n*(n-2)) :
    Ten.level n 7 2 ≤ 1939 ∨ Ten.level n 7 3 ≤ 1197 ∨ Ten.level n 7 5 ≤ 1759 := by
  have h := atFive.bound hn hm hs atFive_ok
  change Ten.level n 7 5 ≤ 1759 ∨ Ten.level n 7 2 ≤ 1939 ∨ Ten.level n 7 3 ≤ 1197 at h
  omega

end Erdos699.Seven.DynamicAP
