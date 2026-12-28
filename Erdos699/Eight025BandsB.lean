module

public import Erdos699.NineSteps

/-!
# Modular inverse certificates from 2^225000000 to 2^368000000

For an interval starting at 2^a the common threshold exponent is
a * 59 / 100 - 1. Each inverse and every signed difference up to 13
is checked by the kernel.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.OrdThree
open FourteenCRT NineLarge

set_option Elab.async false
set_option exponentiation.threshold 1000000000
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000

theorem pair_225_265 :
    pair 132749999 265000000 3 2 (exponent 3 132749999) 132749999 = true := by
  decide +kernel

theorem pair_265_312 :
    pair 156349999 312000000 3 2 (exponent 3 156349999) 156349999 = true := by
  decide +kernel

theorem pair_312_368 :
    pair 184079999 368000000 3 2 (exponent 3 184079999) 184079999 = true := by
  decide +kernel

end Erdos699.Peaks.Eight.OrdThree
