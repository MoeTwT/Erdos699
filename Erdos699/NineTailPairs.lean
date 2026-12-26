module

public import Erdos699.NineTailPairsProof1

/-!
# Column-nine edges and their reusable joint bounds
-/

@[expose] public section
namespace Erdos699.Peaks.Nine.TailPairs

open Fourteen

set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 1000000000

def edges : List Edge := [
  (2,7,750815,677601),
  (2,3,839915,677030),
  (2,3,792665,704889),
  (2,5,831815,690751),
  (2,3,825065,691393),
  (2,5,789965,723840),
  (2,7,857465,671431),
  (2,5,852065,681372),
  (2,5,810215,702029),
  (2,5,823715,699258),
  (2,3,842615,676191),
  (2,7,876365,660285),
  (2,3,865565,668942),
  (2,5,827765,695891),
  (2,3,822365,699839),
  (2,3,707615,710201),
  (2,3,823715,699346)]

def joints : List Joint := [j1,j2,j3,j4,j5,j6,j7,j8,j9,j10,j11,j12,j13,j14,j15,j16,j17]

theorem verified {n : ℕ} (hn : 2^475000000 ≤ n) (hn14 : 14 ≤ n) : Holds n edges :=
  (block1 hn hn14)

private theorem noJoint : ∀ r ∈ ([] : List Joint), r.numeric 1000000 475000000 ∧ r.seed.common := by
  simp

private theorem addJoint {q : Joint} {js : List Joint}
    (hq : q.numeric 1000000 475000000 ∧ q.seed.common)
    (hs : ∀ r ∈ js, r.numeric 1000000 475000000 ∧ r.seed.common) :
    ∀ r ∈ q :: js, r.numeric 1000000 475000000 ∧ r.seed.common :=
  List.forall_mem_cons.mpr ⟨hq, hs⟩

theorem joints_checked : ∀ r ∈ joints, r.numeric 1000000 475000000 ∧ r.seed.common :=
  (addJoint ready1
    (addJoint ready2
    (addJoint ready3
    (addJoint ready4
    (addJoint ready5
    (addJoint ready6
    (addJoint ready7
    (addJoint ready8
    (addJoint ready9
    (addJoint ready10
    (addJoint ready11
    (addJoint ready12
    (addJoint ready13
    (addJoint ready14
    (addJoint ready15
    (addJoint ready16
    (addJoint ready17
    noJoint)))))))))))))))))

end Erdos699.Peaks.Nine.TailPairs
