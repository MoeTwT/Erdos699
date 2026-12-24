module

public import Erdos699.CubicU1944Sieve

/-! # The norm-one residue classes after extracting π -/

@[expose] public section
namespace Erdos699I3.Hessian.U1944.Sieve

set_option maxHeartbeats 65000000 in
set_option maxRecDepth 64000 in
theorem empty_one : run false (1,1,1) [(0,0,0)] short = [] := by
  decide +kernel

end Erdos699I3.Hessian.U1944.Sieve
