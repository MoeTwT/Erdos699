module

public import Erdos699.EightOrd0143Poly232ADataL0
public import Erdos699.EightOrd0143Poly232ADataL1
public import Erdos699.EightOrd0143Poly232ADataR0
public import Erdos699.EightOrd0143Poly232ADataR1

/-!
# Signed interpolation table for form A
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143.P232

noncomputable def L : Signed.Table := LRows0 ++ LRows1

noncomputable def R : Signed.Table := RRows0 ++ RRows1

end Erdos699.Peaks.Eight.Ord0143.P232
