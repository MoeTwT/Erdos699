module

public import Erdos699.NinePeakPairsProof1

/-!
# Column-nine edges and their reusable joint bounds
-/

@[expose] public section
namespace Erdos699.Peaks.Nine.PeakPairs

open Fourteen

set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 1000000000

def edges : List Edge := [
  (5,7,532605,876171),
  (5,7,562605,849792),
  (2,7,630105,883253),
  (5,7,540105,869420)]

def joints : List Joint := [j1,j2,j3,j4]

theorem verified {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) : Holds n edges :=
  (block1 hn hn14)

private theorem noJoint : ∀ r ∈ ([] : List Joint), r.numeric 1000000 100000000 ∧ r.seed.common := by
  simp

private theorem addJoint {q : Joint} {js : List Joint}
    (hq : q.numeric 1000000 100000000 ∧ q.seed.common)
    (hs : ∀ r ∈ js, r.numeric 1000000 100000000 ∧ r.seed.common) :
    ∀ r ∈ q :: js, r.numeric 1000000 100000000 ∧ r.seed.common :=
  List.forall_mem_cons.mpr ⟨hq, hs⟩

theorem joints_checked : ∀ r ∈ joints, r.numeric 1000000 100000000 ∧ r.seed.common :=
  (addJoint ready1
    (addJoint ready2
    (addJoint ready3
    (addJoint ready4
    noJoint))))

end Erdos699.Peaks.Nine.PeakPairs
