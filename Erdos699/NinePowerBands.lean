module

public import Erdos699.NineSteps

/-!
# Modular inverse certificates for the peaks of 2 and 3
-/

@[expose] public section
namespace Erdos699.Peaks.NineLarge
open FourteenCRT

set_option Elab.async false
set_option exponentiation.threshold 1000000000
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000

theorem pair_100_121 :
    pair 61000000 121000000 3 2 (exponent 3 61000000) 61000000 = true := by
  decide +kernel

theorem pair_121_147 :
    pair 73810000 147000000 3 2 (exponent 3 73810000) 73810000 = true := by
  decide +kernel

theorem pair_147_179 :
    pair 89670000 179000000 3 2 (exponent 3 89670000) 89670000 = true := by
  decide +kernel

theorem pair_179_218 :
    pair 109190000 218000000 3 2 (exponent 3 109190000) 109190000 = true := by
  decide +kernel

theorem pair_218_265 :
    pair 132980000 265000000 3 2 (exponent 3 132980000) 132980000 = true := by
  decide +kernel

theorem pair_265_323 :
    pair 161650000 323000000 3 2 (exponent 3 161650000) 161650000 = true := by
  decide +kernel

theorem pair_323_393 :
    pair 197030000 393000000 3 2 (exponent 3 197030000) 197030000 = true := by
  decide +kernel

theorem pair_393_475 :
    pair 239730000 475000000 3 2 (exponent 3 239730000) 239730000 = true := by
  decide +kernel

end Erdos699.Peaks.NineLarge
