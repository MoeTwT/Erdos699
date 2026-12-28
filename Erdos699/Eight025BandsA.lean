module

public import Erdos699.NineSteps

/-!
# Modular inverse certificates from 2^100000000 to 2^225000000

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

theorem pair_100_117 :
    pair 58999999 117000000 3 2 (exponent 3 58999999) 58999999 = true := by
  decide +kernel

theorem pair_117_138 :
    pair 69029999 138000000 3 2 (exponent 3 69029999) 69029999 = true := by
  decide +kernel

theorem pair_138_162 :
    pair 81419999 162000000 3 2 (exponent 3 81419999) 81419999 = true := by
  decide +kernel

theorem pair_162_191 :
    pair 95579999 191000000 3 2 (exponent 3 95579999) 95579999 = true := by
  decide +kernel

theorem pair_191_225 :
    pair 112689999 225000000 3 2 (exponent 3 112689999) 112689999 = true := by
  decide +kernel

end Erdos699.Peaks.Eight.OrdThree
