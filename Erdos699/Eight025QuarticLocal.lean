module

public import Erdos699.Eight025QuarticSmall
public import Erdos699.Eight025QuarticCoeff

/-! # Local height bound for the polynomial quotient -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quartic025
open Cubic025

set_option Elab.async false
set_option maxHeartbeats 300000

variable {A B C D : Tri}

theorem quotient_small {s : ℕ} (ha : A.good 3) (hb : B.good 4) (hc : C.good 6)
    (hd : D.good 7) (hs : s ≤ 3) : (quotient A B C D 3 s).natAbs ≤ 2^100 := by
  have hα := alpha_bound ha hb hc hd
  have hβ := beta_bound hb hc hd
  have hγ := gamma_bound ha hb hc hd
  have hγ' : (-gamma A B C D).natAbs ≤ 2^16 := by rw [Int.natAbs_neg]; exact hγ
  have h0 : (0:ℤ).natAbs ≤ 2^16 := by decide
  unfold quotient
  apply residual_bound ha hb hc hd hs hα hβ hγ
  · exact raw_zero ha hb hc hd h0 hβ hα
  exact raw_zero ha hb hc hd hβ h0 hγ'

end Erdos699.Peaks.Eight.Quartic025
