module

public import Erdos699.SevenCRTQuotient
import Erdos699.SevenCRT550

/-!
# A lower bound of 2^900000000 for the residue class (0, 2, 1)
-/

@[expose] public section
namespace Erdos699.Seven.LargeCRT

set_option Elab.async false
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000

private noncomputable def q : Nat := sevenCRTQuot! 360000000 118000000 175000000

private theorem prod : q < blockPow 5 118000000 * blockPow 3 175000000 := by decide +kernel
private theorem size : blockPow 2 900000000 ≤ q * blockPow 2 360000000 := by decide +kernel
private theorem res5 : q * blockPow 2 360000000 % blockPow 5 118000000 = 1 := by decide +kernel
private theorem res3 : q * blockPow 2 360000000 % blockPow 3 175000000 = 2 := by decide +kernel

private theorem verified : test021 900000000 360000000 118000000 175000000 q = true := by
  simp only [test021, decide_eq_true_eq]
  exact ⟨prod,size,res5,res3⟩

theorem rise900 : Rise021 550000000 900000000 :=
  ⟨360000000,118000000,175000000,q,by decide +kernel,by decide +kernel,by decide +kernel,verified⟩

end Erdos699.Seven.LargeCRT
