module

public import Erdos699.EightGeoSignedInitial
public import Erdos699.EightGeoSignedAxes

/-!
# Grid equations with the full row multiplicities of both certificates
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Geo
set_option Elab.async false
set_option exponentiation.threshold 1000000

theorem signed87_full {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2) (hn : 2^100000000 ≤ n) :
    FullAt n j 261 FlatThree.P87.m :=
  restore_axes hij hj (signed87 hij hj hn) (by decide +kernel)

theorem signed118_full {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2) :
    FullAt n j 404 TrimSeven.P118.m :=
  restore_axes hij hj (signed118 hij hj) (by decide +kernel)

end Erdos699.Peaks.Eight.Quint.Geo
