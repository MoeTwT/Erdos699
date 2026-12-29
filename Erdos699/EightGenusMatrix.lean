module

public import Erdos699.EightGenusOrigin
public import Erdos699.EightGeoSignedMatrix
public import Erdos699.EightGeoSignedGenusCut

/-! # The two costs of the vector of triangular grid entries -/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Geo.CutGrid
open Finset Cut
set_option Elab.async false
set_option maxHeartbeats 2100000
set_option maxRecDepth 12000

theorem entries_sum (μ f : GridPt → ℕ) (g : ℕ → ℕ) (h : ∀ p, f p = g (μ p)) :
    ((entries μ).map g).sum = ∑ p ∈ triangleGrid, f p := by
  rw [Price.grid_sum]
  simp only [entries,pts,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil,sum_range_succ,sum_range_zero,h,add_assoc,add_zero,zero_add]

theorem energy_entries (μ : GridPt → ℕ) :
    Price.energy (entries μ) = ∑ p ∈ triangleGrid, μ p * (μ p-1) :=
  entries_sum μ _ (fun m => m*(m-1)) (fun _ => rfl)

theorem support_entries (μ : GridPt → ℕ) :
    Price.support (entries μ) = (triangleGrid.filter (fun p => 0 < μ p)).card := by
  have hh (x : List ℕ) : Price.support x = (x.map (fun m => if 0 < m then 1 else 0)).sum := by
    induction x with
    | nil => rfl
    | cons a x ih =>
      by_cases h : 0 < a <;> simp [Price.support,h] at ih ⊢ <;> omega
  rw [hh,entries_sum μ (fun p => if 0 < μ p then 1 else 0) _ (fun _ => rfl)]
  rw [← sum_filter,sum_const,smul_eq_mul,mul_one]

theorem price_impossible {μ : GridPt → ℕ} {p : Pattern} {u v : Gap}
    {G N : ℕ} {ws : List Extra} {cert : Price.Proof}
    (h : Data μ p u v)
    (hG : (∑ q ∈ triangleGrid, μ q * (μ q-1)) ≤ G)
    (hN : (triangleGrid.filter (fun q => 0 < μ q)).card ≤ N)
    (hc : Price.check G N (equations p u v) (constraints p u v ws) cert = true) : False := by
  rw [← energy_entries] at hG
  rw [← support_entries] at hN
  apply Price.reject hG hN (equations_ok h) (c:=constraints p u v ws) (p:=cert) _ hc
  intro r hr
  rcases List.mem_cons.mp hr with rfl|hr
  · exact cap_ok h
  · obtain ⟨w,_,rfl⟩ := List.mem_map.mp hr
    exact extra_ok h w

end Erdos699.Peaks.Eight.Quint.Geo.CutGrid
