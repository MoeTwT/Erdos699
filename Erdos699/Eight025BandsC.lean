module

public import Erdos699.NineSteps

/-!
# Modular inverse certificates from 2^368000000 to 2^500000000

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

theorem pair_368_434 :
    pair 217119999 434000000 3 2 (exponent 3 217119999) 217119999 = true := by
  decide +kernel

theorem pair_434_500 :
    pair 256059999 500000000 3 2 (exponent 3 256059999) 256059999 = true := by
  decide +kernel

end Erdos699.Peaks.Eight.OrdThree
