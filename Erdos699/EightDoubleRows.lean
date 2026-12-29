module

public import Erdos699.EightDoubleRow
import Mathlib.Data.List.Range

/-!
# All multiplicity sections of a prescribed total order

Choose the entries from the right, spending at most the remaining total.
Labels above the row index are forced to have zero multiplicity.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide

set_option Elab.async false
set_option maxHeartbeats 1500000

def choices (t i u : ℕ) : List ℕ :=
  if i ≤ t then List.range (u+1) else [0]

def rows (t n : ℕ) : List Row :=
  (choices t 7 n).flatMap fun h =>
  (choices t 6 (n-h)).flatMap fun g =>
  (choices t 5 (n-h-g)).flatMap fun f =>
  (choices t 4 (n-h-g-f)).flatMap fun e =>
  (choices t 3 (n-h-g-f-e)).flatMap fun d =>
  (choices t 2 (n-h-g-f-e-d)).flatMap fun c =>
  (choices t 1 (n-h-g-f-e-d-c)).map fun b =>
    ⟨n-h-g-f-e-d-c-b,b,c,d,e,f,g,h⟩

private theorem mem_choices {t i u k : ℕ} (hu : k ≤ u) (hz : t < i → k = 0) :
    k ∈ choices t i u := by
  unfold choices
  split
  · exact List.mem_range.mpr (by omega)
  · simp [hz (by omega)]

theorem mem_rows {r : Row} {t d : ℕ} (_ht : t < 8) (hd : r.total = d)
    (h : ∀ i, t < i → i < 8 → r.get i = 0) : r ∈ rows t d := by
  obtain ⟨a,b,c,u,e,f,g,v⟩ := r
  change a+b+c+u+e+f+g+v = d at hd
  unfold rows
  refine List.mem_flatMap.mpr ⟨v, mem_choices (by omega) (fun h' => h 7 h' (by decide)), ?_⟩
  refine List.mem_flatMap.mpr ⟨g, mem_choices (by omega) (fun h' => h 6 h' (by decide)), ?_⟩
  refine List.mem_flatMap.mpr ⟨f, mem_choices (by omega) (fun h' => h 5 h' (by decide)), ?_⟩
  refine List.mem_flatMap.mpr ⟨e, mem_choices (by omega) (fun h' => h 4 h' (by decide)), ?_⟩
  refine List.mem_flatMap.mpr ⟨u, mem_choices (by omega) (fun h' => h 3 h' (by decide)), ?_⟩
  refine List.mem_flatMap.mpr ⟨c, mem_choices (by omega) (fun h' => h 2 h' (by decide)), ?_⟩
  refine List.mem_map.mpr ⟨b, mem_choices (by omega) (fun h' => h 1 h' (by decide)), ?_⟩
  simp only [show d-v-g-f-e-u-c-b = a by omega]

end Erdos699.Peaks.Eight.Quint.Wide
