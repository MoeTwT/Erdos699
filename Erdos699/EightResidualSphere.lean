module

public import Erdos699.EightGeoSignedSphereChart
public import Erdos699.EightResidualCheck

/-! # Filtering the integer points of a multiplicity ellipsoid by second moments -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Geo.Priced.Full22
open Cut CutGrid CrossLines Full18 ResidualCheck
set_option Elab.async false
set_option maxHeartbeats 1600000

theorem exclude_filtered {p : Pattern} {u v : Loss} {μ : GridPt → ℕ}
    (h : Conditions 36 μ p u v) (hv : Possible p.d μ) (hr : Necessary p.d μ)
    {extra : List Extra} {a : Sphere.Chart} {t : Sphere.Tree} {xs ys : List (List ℕ)}
    (ha : a.check ((p.d-1)*(p.d-2)) (eqs p u v) (rules p u v extra) = true)
    (ht : a.traverse xs t = true)
    (hf : xs.filter (passes u v) = ys)
    (hs : ∀ x ∈ ys, Classified p.d x) : False := by
  have hc : Holds (CutGrid.entries μ) (rules p u v extra) := by
    intro r hr'
    rcases List.mem_cons.mp hr' with rfl|hr'
    · exact cap_ok h
    · obtain ⟨w,_,rfl⟩ := List.mem_map.mp hr'
      exact extra_ok h w
  have hx : CutGrid.entries μ ∈ xs :=
    Sphere.Chart.exhaust (by simp [CutGrid.entries,pts]) (eqs_ok h) hc h.energy ha ht
  have hy : CutGrid.entries μ ∈ ys := hf ▸ List.mem_filter.mpr ⟨hx, passes_ok h hr⟩
  obtain ⟨s,hh⟩ := hv
  obtain ⟨c,hc⟩ := hs _ hy s
  exact hh c hc

end Erdos699.Peaks.Eight.Quint.Geo.Priced.Full22
