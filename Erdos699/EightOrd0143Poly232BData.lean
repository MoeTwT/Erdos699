module

public import Erdos699.EightOrd0143Poly232BDataP0
public import Erdos699.EightOrd0143Poly232BDataP1
public import Erdos699.EightOrd0143Poly232BDataP2
public import Erdos699.EightOrd0143Poly232BDataQ0
public import Erdos699.EightOrd0143Poly232BDataQ1

/-!
# Signed interpolation table for form B
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143.P232

noncomputable def P : Signed.Table := PRows0 ++ PRows1 ++ PRows2

noncomputable def Q : Signed.Table := QRows0 ++ QRows1

end Erdos699.Peaks.Eight.Ord0143.P232
