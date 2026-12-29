module

public import Erdos699.EightGeoScan

/-! # Exhaustion of the decic sections with at least seventeen free marks -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Geo
set_option Elab.async false
set_option maxHeartbeats 50000000
set_option maxRecDepth 60000

theorem checked : (sections 3 10).all scan = true := by
  decide +kernel

end Erdos699.Peaks.Eight.Quint.Geo
