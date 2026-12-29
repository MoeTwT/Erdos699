module

public import Erdos699.NineSteps

/-! # Modular inverse certificate from 2^500000000 to 2^588000000 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.OrdThree
open FourteenCRT NineLarge

set_option Elab.async false
set_option exponentiation.threshold 2000000000
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000

theorem pair_500_588 :
    pair 294999999 588000000 3 2 (exponent 3 294999999) 294999999 = true := by
  decide +kernel

end Erdos699.Peaks.Eight.OrdThree
