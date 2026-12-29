module

public import Erdos699.EightFiveTest
import Mathlib.Data.List.Range

/-! # All sorted quintic sections with at least two distinct labels -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.FiveScan

set_option Elab.async false
set_option maxHeartbeats 2000000

def rows (t : ℕ) : List Roots :=
  (List.range (t+1)).flatMap fun e =>
  (List.range (e+1)).flatMap fun d =>
  (List.range (d+1)).flatMap fun c =>
  (List.range (c+1)).flatMap fun b =>
  (List.range (b+1)).flatMap fun a =>
    if a < e then [⟨a,b,c,d,e⟩] else []

theorem mem_rows {R : Roots} {t : ℕ} (h : R.sorted t) : R ∈ rows t := by
  obtain ⟨a,b,c,d,e⟩ := R
  change a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ d ≤ e ∧ e ≤ t ∧ a < e at h
  exact List.mem_flatMap.mpr ⟨e,List.mem_range.mpr (by omega),List.mem_flatMap.mpr
    ⟨d,List.mem_range.mpr (by omega),List.mem_flatMap.mpr
    ⟨c,List.mem_range.mpr (by omega),List.mem_flatMap.mpr
    ⟨b,List.mem_range.mpr (by omega),List.mem_flatMap.mpr
    ⟨a,List.mem_range.mpr (by omega),by simp [h.2.2.2.2.2]⟩⟩⟩⟩⟩

end Erdos699.Peaks.Eight.Quint.FiveScan
